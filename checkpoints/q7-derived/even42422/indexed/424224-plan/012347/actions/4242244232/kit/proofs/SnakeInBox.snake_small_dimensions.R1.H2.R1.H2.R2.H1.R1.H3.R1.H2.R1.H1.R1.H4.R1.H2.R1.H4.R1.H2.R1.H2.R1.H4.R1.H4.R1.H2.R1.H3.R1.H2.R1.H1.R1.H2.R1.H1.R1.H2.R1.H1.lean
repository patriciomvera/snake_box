import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s26849 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 211867) (lf 3589) (lf 3589)) (node (lf 24471752326) (lf 27432884296) (lf 24471752326) (lf 24471752326)) (node (lf 11964549641) (lf 12937530990600) (lf 11964549641) (lf 11964549641)) (lf 62245581)) (node (node (lf 27017945737) (lf 7259545943953432) (lf 27017945737) (lf 27017945737)) (node (lf 23264578189) (lf 29972569102) (lf 23264578189) (lf 23264578189)) (node (lf 108179) (lf 8601223407130636) (lf 108179) (lf 108179)) (lf 33484559065)) (node (node (lf 38084237) (lf 8949358694788126) (lf 38084237) (lf 38084237)) (node (lf 32932981397) (lf 15349719267364) (lf 32932981397) (lf 32932981397)) (node (lf 114397) (lf 25274906680) (lf 114397) (lf 114397)) (lf 210207)) (node (node (lf 41760403) (lf 27428165686) (lf 41760403) (lf 41760403)) (node (lf 50428596) (lf 28369254456) (lf 50428596) (lf 50428596)) (node (lf 64346853) (lf 32779563056) (lf 64346853) (lf 64346853)) (lf 209221))) (node (node (node (lf 5509637) (lf 6344751189086224) (lf 5509637) (lf 5509637)) (node (lf 7663276581) (lf 33341632596) (lf 7663276581) (lf 7663276581)) (node (lf 61709003) (lf 21511561228) (lf 61709003) (lf 61709003)) (lf 62773993)) (node (node (lf 53287563) (lf 33325903896) (lf 53287563) (lf 53287563)) (node (lf 8737020433) (lf 16385203297294) (lf 8737020433) (lf 8737020433)) (node (lf 61017) (lf 8316450161850382) (lf 61017) (lf 61017)) (lf 34291445439)) (node (node (lf 13906453) (lf 86056) (lf 13906453) (lf 13906453)) (node (lf 25683650215) (lf 28363485222) (lf 25683650215) (lf 25683650215)) (node (lf 24422989) (lf 22026412068) (lf 24422989) (lf 24422989)) (lf 208167)) (node (node (lf 25677872783) (lf 30120394836) (lf 25677872783) (lf 25677872783)) (node (lf 34276212407) (lf 16247776401468) (lf 34276212407) (lf 34276212407)) (node (lf 62770887) (lf 15968178829368) (lf 62770887) (lf 62770887)) (lf 221525))) (node (node (node (lf 43330181) (lf 24196966416) (lf 43330181) (lf 43330181)) (node (lf 15965644998792) (lf 28355616776) (lf 15965644998792) (lf 15965644998792)) (node (lf 8318657665534092) (lf 11426236222476) (lf 8318657665534092) (lf 8318657665534092)) (lf 13096848483985460)) (node (node (lf 23257750149) (lf 7894513913724952) (lf 23257750149) (lf 23257750149)) (node (lf 32527967890) (lf 15971277393940) (lf 32527967890) (lf 32527967890)) (node (lf 126687) (lf 12939141607444) (lf 126687) (lf 126687)) (lf 203659)) (node (node (lf 14592728181380) (lf 7894516061208616) (lf 14592728181380) (lf 14592728181380)) (node (lf 8739122713) (lf 15349720840234) (lf 8739122713) (lf 8739122713)) (node (lf 59095713) (lf 8600951750447140) (lf 59095713) (lf 59095713)) (lf 205107)) (node (node (lf 13215790084240) (lf 7473267276291124) (lf 13215790084240) (lf 13215790084240)) (node (lf 8740172337) (lf 16386966215788) (lf 8740172337) (lf 8740172337)) (lf 65393381) (lf 221537))) (node (node (node (lf 52252295) (lf 27418204176) (lf 52252295) (lf 52252295)) (node (lf 6051088909) (lf 29972568076) (lf 6051088909) (lf 6051088909)) (node (lf 59088529) (lf 12938067865612) (lf 59088529) (lf 59088529)) (lf 33353271)) (node (node (lf 14175577117830) (lf 33325903896) (lf 14175577117830) (lf 14175577117830)) (node (lf 15718443557) (lf 29979918396) (lf 15718443557) (lf 15718443557)) (node (lf 31765017) (lf 22858985514) (lf 31765017) (lf 31765017)) (lf 211217)) (node (node (lf 7656974857) (lf 33331146796) (lf 7656974857) (lf 7656974857)) (node (lf 5624718865319612440) (lf 28371355696) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 32542149860) (lf 13079533871146) (lf 32542149860) (lf 32542149860)) (lf 212283)) (node (node (lf 24338844293) (lf 30112530486) (lf 24338844293) (lf 24338844293)) (node (lf 28642218693) (lf 12253577372680) (lf 28642218693) (lf 28642218693)) (lf 62248651) (lf 201071)))) (node (node (node (node (lf 9735) (lf 6062176698642448) (lf 9735) (lf 9735)) (node (lf 30917873286) (lf 30117249096) (lf 30917873286) (lf 30917873286)) (node (lf 11547632701049864) (lf 6909074462504968) (lf 11547632701049864) (lf 11547632701049864)) (lf 16317982808236)) (node (node (lf 7047339141565572) (lf 23125317656) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31855040141) (lf 14522663851022) (lf 31855040141) (lf 31855040141)) (node (lf 15725791765) (lf 11289065703438) (lf 15725791765) (lf 15725791765)) (lf 17144231350488)) (node (node (lf 21647137417) (lf 27421874206) (lf 21647137417) (lf 21647137417)) (node (lf 16792832795796) (lf 15971281588260) (lf 16792832795796) (lf 16792832795796)) (node (lf 113307) (lf 13494292351036) (lf 113307) (lf 113307)) (lf 218399)) (node (node (lf 38133573644) (lf 28504533056) (lf 38133573644) (lf 38133573644)) (node (lf 97855) (lf 28371355704) (lf 97855) (lf 97855)) (node (lf 64342693) (lf 16243057784880) (lf 64342693) (lf 64342693)) (lf 211277))) (node (node (node (lf 9705989) (lf 7470651104317456) (lf 9705989) (lf 9705989)) (node (lf 14107824677) (lf 34150087776) (lf 14107824677) (lf 14107824677)) (node (lf 105037) (lf 13490529011724) (lf 105037) (lf 105037)) (lf 62511336)) (node (node (lf 53302923) (lf 7049264343574552) (lf 53302923) (lf 53302923)) (node (lf 20897309151248) (lf 15346493835284) (lf 20897309151248) (lf 20897309151248)) (node (lf 36375) (lf 21513662484) (lf 36375) (lf 36375)) (lf 17557085600958)) (node (node (lf 4974933052512019460) (lf 7471478959269928) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 33201942183) (lf 14525354507302) (lf 33201942183) (lf 33201942183)) (node (lf 58043085) (lf 16239836553252) (lf 58043085) (lf 58043085)) (lf 204075)) (node (node (lf 7824008820894862) (lf 114784) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 34141732534) (lf 16246166313022) (lf 34141732534) (lf 34141732534)) (node (lf 8671741968485542) (lf 13494536666168) (lf 8671741968485542) (lf 8671741968485542)) (lf 217431))) (node (node (node (lf 3936775) (lf 24465402896) (lf 3936775) (lf 3936775)) (node (lf 20492642702858) (lf 29966233608) (lf 20492642702858) (lf 20492642702858)) (node (lf 11759152057324558) (lf 6626363069977612) (lf 11759152057324558) (lf 11759152057324558)) (lf 33484557013)) (node (node (lf 14041896524426) (lf 7895063669542936) (lf 14041896524426) (lf 14041896524426)) (node (lf 7664330277) (lf 16383594257428) (lf 7664330277) (lf 7664330277)) (node (lf 126615) (lf 8316450967156756) (lf 126615) (lf 126615)) (lf 209815)) (node (node (lf 8138247) (lf 8739490753450024) (lf 8138247) (lf 8138247)) (node (lf 8739121705) (lf 15971283161130) (lf 8739121705) (lf 8739121705)) (node (lf 54885) (lf 15965226033190) (lf 54885) (lf 54885)) (lf 219445)) (node (node (lf 7894515137982608) (lf 30112006196) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 11263474171670576) (lf 11013942417416) (lf 11263474171670576) (lf 11263474171670576)) (lf 65393353) (lf 199017))) (node (node (node (lf 9804456457) (lf 30102568976) (lf 9804456457) (lf 9804456457)) (node (lf 14641550861) (lf 29967278092) (lf 14641550861) (lf 14641550861)) (node (lf 115405) (lf 16786373242892) (lf 115405) (lf 115405)) (lf 65400503)) (node (node (lf 74257) (lf 8948396622106654) (lf 74257) (lf 74257)) (node (lf 15719492117) (lf 31733923948) (lf 15719492117) (lf 15719492117)) (node (lf 56994457) (lf 16240655521834) (lf 56994457) (lf 56994457)) (lf 198933)) (node (node (lf 9857679021583368) (lf 8738254339730476) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 16541227) (lf 31733897264) (lf 16541227) (lf 16541227)) (node (lf 27576901) (lf 16240641863722) (lf 27576901) (lf 27576901)) (lf 209815)) (node (node (lf 15691170269828) (lf 8739493974675520) (lf 15691170269828) (lf 15691170269828)) (node (lf 15696548434117) (lf 5851894024521736) (lf 15696548434117) (lf 15696548434117)) (lf 62772907) (lf 218023)))) (node (node (node (node (lf 71301) (lf 8736188997316624) (lf 71301) (lf 71301)) (node (lf 5513169417) (lf 28507678796) (lf 5513169417) (lf 5513169417)) (node (lf 56988357) (lf 11014211902476) (lf 56988357) (lf 56988357)) (lf 25166254492750)) (node (node (lf 7048439728771716) (lf 7470927055968280) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 31859235469) (lf 29967806478) (lf 31859235469) (lf 31859235469)) (node (lf 32941388501) (lf 19073622030) (lf 32941388501) (lf 32941388501)) (lf 65147)) (node (node (lf 11014615144584) (lf 30106239006) (lf 11014615144584) (lf 11014615144584)) (node (lf 7664854567) (lf 16383598451748) (lf 7664854567) (lf 7664854567)) (node (lf 108187) (lf 11429457447972) (lf 108187) (lf 108187)) (lf 202021)) (node (node (lf 19528695162892) (lf 33338486856) (lf 19528695162892) (lf 19528695162892)) (node (lf 8740695583) (lf 31733897272) (lf 8740695583) (lf 8740695583)) (node (lf 29151847) (lf 16244131530800) (lf 29151847) (lf 29151847)) (lf 213327))) (node (node (node (lf 18106885) (lf 8948394743058448) (lf 18106885) (lf 18106885)) (node (lf 14105727497) (lf 14518635730952) (lf 14105727497) (lf 14105727497)) (node (lf 11688645605233676) (lf 16789063919628) (lf 11688645605233676) (lf 11688645605233676)) (lf 64874163)) (node (node (lf 20191755) (lf 24199063576) (lf 20191755) (lf 20191755)) (node (lf 91699) (lf 28358762516) (lf 91699) (lf 91699)) (node (lf 114393) (lf 6625951826855956) (lf 114393) (lf 114393)) (lf 33354337)) (node (node (lf 24333593221) (lf 7049403930012712) (lf 24333593221) (lf 24333593221)) (node (lf 16929599868054) (lf 16246160021542) (lf 16929599868054) (lf 16929599868054)) (node (lf 65119) (lf 15964957601828) (lf 65119) (lf 65119)) (lf 201009)) (node (node (lf 30241275545) (lf 7260511774731316) (lf 30241275545) (lf 30241275545)) (node (lf 34141465758) (lf 16246167885892) (lf 34141465758) (lf 34141465758)) (node (lf 12673603213496360) (lf 8387374836385852) (lf 12673603213496360) (lf 12673603213496360)) (lf 215387))) (node (node (node (lf 18632199) (lf 7894512839983120) (lf 18632199) (lf 18632199)) (node (lf 31452124810) (lf 14526151952392) (lf 31452124810) (lf 31452124810)) (node (lf 62758543) (lf 18805186572) (lf 62758543) (lf 62758543)) (lf 17075377129684)) (node (node (lf 10607664647) (lf 27420301336) (lf 10607664647) (lf 10607664647)) (node (lf 8201201173) (lf 28363538470) (lf 8201201173) (lf 8201201173)) (node (lf 23374409) (lf 22053679140) (lf 23374409) (lf 23374409)) (lf 206089)) (node (node (lf 40185479) (lf 27424495656) (lf 40185479) (lf 40185479)) (node (lf 16255314457) (lf 16797527500842) (lf 16255314457) (lf 16255314457)) (node (lf 58987) (lf 6697972254930982) (lf 58987) (lf 58987)) (lf 214327)) (node (node (lf 10280715588489253) (lf 25817546806) (lf 10280715588489253) (lf 10280715588489253)) (node (lf 50691232) (lf 9638995040264) (lf 50691232) (lf 50691232)) (lf 8741766846058664) (lf 207209))) (node (node (node (lf 4758337232222555140) (lf 6344065068055576) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8200149517) (lf 12938077042700) (lf 8200149517) (lf 8200149517)) (node (lf 59085457) (lf 8316449893414924) (lf 59085457) (lf 59085457)) (lf 66973367)) (node (node (lf 6581131785) (lf 80926) (lf 6581131785) (lf 6581131785)) (node (lf 25414690469) (lf 14522669618212) (lf 25414690469) (lf 25414690469)) (node (lf 65385161) (lf 41971760) (lf 65385161) (lf 65385161)) (lf 213273)) (node (node (lf 29165431433) (lf 8950872402335788) (lf 29165431433) (lf 29165431433)) (node (lf 96829) (lf 14525089216562) (lf 96829) (lf 96829)) (node (lf 28625445) (lf 8316453919946794) (lf 28625445) (lf 28625445)) (lf 217409)) (node (node (lf 20210784423430) (lf 8739906291539008) (lf 20210784423430) (lf 20210784423430)) (node (lf 15696548432516) (lf 8174062599686152) (lf 15696548432516) (lf 15696548432516)) (lf 121453) (lf 205173)))) (node (node (node (node (lf 75403) (lf 6344063994313744) (lf 75403) (lf 75403)) (node (lf 14105727527) (lf 28508203086) (lf 14105727527) (lf 14105727527)) (node (lf 61190857) (lf 6624851241478156) (lf 61190857) (lf 61190857)) (lf 66969295)) (node (node (lf 11279883) (lf 26883428376) (lf 11279883) (lf 11279883)) (node (lf 16243074880652) (lf 15971275821070) (lf 16243074880652) (lf 16243074880652)) (node (lf 8600134121530516) (lf 12938336301070) (lf 8600134121530516) (lf 8600134121530516)) (lf 33355375)) (node (node (lf 40708755) (lf 24471694376) (lf 40708755) (lf 40708755)) (node (lf 5586648824694721558) (lf 14522670142502) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 113245) (lf 11704335356964) (lf 113245) (lf 113245)) (lf 197927)) (node (node (lf 19666403081742) (lf 34144844876) (lf 19666403081742) (lf 19666403081742)) (node (lf 33324599) (lf 14526165583932) (lf 33324599) (lf 33324599)) (node (lf 62771943) (lf 16791473516594) (lf 62771943) (lf 62771943)) (lf 212309))) (node (node (node (lf 51712645) (lf 33323806736) (lf 51712645) (lf 51712645)) (node (lf 31317118601) (lf 14521856968712) (lf 31317118601) (lf 31317118601)) (node (lf 53840525) (lf 6625950753114124) (lf 53840525) (lf 53840525)) (lf 16271059509)) (node (node (lf 20208141) (lf 7050088977301528) (lf 20208141) (lf 20208141)) (node (lf 32662973107) (lf 29969379348) (lf 32662973107) (lf 32662973107)) (node (lf 108231) (lf 12939141603348) (lf 108231) (lf 108231)) (lf 51571114048)) (node (node (lf 12389946041476) (lf 8949360036965416) (lf 12389946041476) (lf 12389946041476)) (node (lf 7664855593) (lf 29975142442) (lf 7664855593) (lf 7664855593)) (node (lf 130783) (lf 8175715625236516) (lf 130783) (lf 130783)) (lf 208177)) (node (node (lf 25946305169) (lf 7472854959427636) (lf 25946305169) (lf 25946305169)) (node (lf 17071677) (lf 16248990390376) (lf 17071677) (lf 17071677)) (node (lf 65393383) (lf 8390123615475772) (lf 65393383) (lf 65393383)) (lf 211297))) (node (node (node (lf 52236935) (lf 26881331216) (lf 52236935) (lf 52236935)) (node (lf 8200149547) (lf 16247762769928) (lf 8200149547) (lf 8200149547)) (node (lf 106189) (lf 15961736372236) (lf 106189) (lf 106189)) (lf 16868812368052)) (node (node (lf 9505142734590982) (lf 8951007156935704) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 8202250789) (lf 58540080) (lf 8202250789) (lf 8202250789)) (node (lf 31769177) (lf 22322114598) (lf 31769177) (lf 31769177)) (lf 206093)) (node (node (lf 48049799) (lf 33330098216) (lf 48049799) (lf 48049799)) (node (lf 16255308313) (lf 58486832) (lf 16255308313) (lf 16255308313)) (node (lf 124645) (lf 8386822127777830) (lf 124645) (lf 124645)) (lf 202041)) (node (node (lf 24338846373) (lf 8950873744513078) (lf 24338846373) (lf 24338846373)) (node (lf 13576213061) (lf 6624438387743752) (lf 13576213061) (lf 13576213061)) (lf 29152811) (lf 203117))) (node (node (node (lf 20573393543) (lf 22588444696) (lf 20573393543) (lf 20573393543)) (node (lf 14645746213) (lf 15972885909516) (lf 14645746213) (lf 14645746213)) (node (lf 108115) (lf 8316587332369420) (lf 108115) (lf 108115)) (lf 31779385)) (node (node (lf 18698144586760) (lf 24200636446) (lf 18698144586760) (lf 18698144586760)) (node (lf 32930883237) (lf 15348377084964) (lf 32930883237) (lf 32930883237)) (node (lf 47691) (lf 31717382192) (lf 47691) (lf 47691)) (lf 215325)) (node (node (lf 14864921996436) (lf 28501387316) (lf 14864921996436) (lf 14864921996436)) (node (lf 31277) (lf 16246163167282) (lf 31277) (lf 31277)) (node (lf 62247653) (lf 23905461296) (lf 62247653) (lf 62247653)) (lf 200005)) (node (node (lf 20217230544390) (lf 8741143242129472) (lf 20217230544390) (lf 20217230544390)) (node (lf 60658375) (lf 8174200038640648) (lf 60658375) (lf 60658375)) (lf 25028547090476) (lf 199555))))) (node (node (node (node (node (lf 5637) (lf 213375) (lf 5637) (lf 5637)) (node (lf 30917873831) (lf 27701320776) (lf 30917873831) (lf 30917873831)) (node (lf 14112033289) (lf 15961199501320) (lf 14112033289) (lf 14112033289)) (lf 62245549)) (node (node (lf 27022140041) (lf 7470652178059288) (lf 27022140041) (lf 27022140041)) (node (lf 31855040165) (lf 14521858541582) (lf 31855040165) (lf 31855040165)) (node (lf 109141) (lf 11015017736206) (lf 109141) (lf 109141)) (lf 17144231350488)) (node (node (lf 21647138441) (lf 25811255326) (lf 21647138441) (lf 21647138441)) (node (lf 32930876053) (lf 14525353983012) (lf 32930876053) (lf 32930876053)) (node (lf 113363) (lf 31180509240) (lf 113363) (lf 113363)) (lf 213279)) (node (node (lf 41760395) (lf 28501911606) (lf 41760395) (lf 41760395)) (node (lf 50428588) (lf 29979867192) (lf 50428588) (lf 50428588)) (node (lf 62245573) (lf 13081949796400) (lf 62245573) (lf 62245573)) (lf 211273))) (node (node (node (lf 9703941) (lf 6415119933788176) (lf 9703941) (lf 9703941)) (node (lf 6587435529) (lf 34146942036) (lf 6587435529) (lf 6587435529)) (node (lf 61710027) (lf 12253578421260) (lf 61710027) (lf 61710027)) (lf 122605)) (node (node (lf 40705675) (lf 77848) (lf 40705675) (lf 40705675)) (node (lf 8737018385) (lf 16795909548046) (lf 8737018385) (lf 8737018385)) (node (lf 45591) (lf 8386818906552334) (lf 45591) (lf 45591)) (lf 34291441343)) (node (node (lf 22295061) (lf 34135407656) (lf 22295061) (lf 22295061)) (node (lf 25683650199) (lf 29974097958) (lf 25683650199) (lf 25683650199)) (node (lf 47701) (lf 12941289087012) (lf 47701) (lf 47701)) (lf 197931)) (node (node (lf 25677346447) (lf 33341632596) (lf 25677346447) (lf 25677346447)) (node (lf 34276212383) (lf 16383604743228) (lf 34276212383) (lf 34276212383)) (node (lf 62770855) (lf 16243057784888) (lf 62770855) (lf 62770855)) (lf 210263))) (node (node (node (lf 51718789) (lf 6767925729979408) (lf 51718789) (lf 51718789)) (node (lf 31182900360) (lf 29966229512) (lf 31182900360) (lf 31182900360)) (node (lf 106063) (lf 6626088192068620) (lf 106063) (lf 106063)) (lf 33484564181)) (node (node (lf 11839114384516) (lf 8738938850148376) (lf 11839114384516) (lf 11839114384516)) (node (lf 32528492178) (lf 15972888006676) (lf 32528492178) (lf 32528492178)) (node (lf 114327) (lf 15962810118164) (lf 114327) (lf 114327)) (lf 204035)) (node (node (lf 77335) (lf 8738940997632040) (lf 77335) (lf 77335)) (node (lf 16257413687) (lf 14525355555882) (lf 16257413687) (lf 16257413687)) (node (lf 59093665) (lf 6626366559638566) (lf 59093665) (lf 59093665)) (lf 207155)) (node (node (lf 15414813339792) (lf 27696077876) (lf 15414813339792) (lf 15414813339792)) (node (lf 17070649) (lf 16799283079276) (lf 17070649) (lf 17070649)) (lf 61196969) (lf 197987))) (node (node (node (lf 70153) (lf 8950868644239376) (lf 70153) (lf 70153)) (node (lf 14641550885) (lf 15346491738124) (lf 14641550885) (lf 14641550885)) (node (lf 106129) (lf 13487825776652) (lf 106129) (lf 106129)) (lf 65400563)) (node (node (lf 14177456430730) (lf 34131213336) (lf 14177456430730) (lf 14177456430730)) (node (lf 15718443541) (lf 29980442686) (lf 15718443541) (lf 15718443541)) (node (lf 59093717) (lf 12942120613930) (lf 59093717) (lf 59093717)) (lf 213265)) (node (node (lf 9855475836790792) (lf 88108) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 16546355) (lf 29981968432) (lf 16546355) (lf 16546355)) (node (lf 117349) (lf 16240641859626) (lf 117349) (lf 117349)) (lf 215355)) (node (node (lf 30783396517) (lf 33333768246) (lf 30783396517) (lf 30783396517)) (node (lf 30791799493) (lf 21510516744) (lf 30791799493) (lf 30791799493)) (lf 62248619) (lf 203119)))) (node (node (node (node (lf 9739) (lf 6765864145661968) (lf 9739) (lf 9739)) (node (lf 86569) (lf 33338486856) (lf 86569) (lf 86569)) (node (lf 11547632701048840) (lf 8175711867140104) (lf 11547632701048840) (lf 11547632701048840)) (lf 122479)) (node (node (lf 7048438653193348) (lf 6345027140737048) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 25412586125) (lf 29967802382) (lf 25412586125) (lf 25412586125)) (node (lf 6128983214411523140) (lf 6625951021549582) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 33484820696)) (node (node (lf 38083209) (lf 8950870523287582) (lf 38083209) (lf 38083209)) (node (lf 16791892478100) (lf 15972892200996) (lf 16791892478100) (lf 16791892478100)) (node (lf 128735) (lf 15968193531964) (lf 128735) (lf 128735)) (lf 220447)) (node (node (lf 38141962252) (lf 98368) (lf 38141962252) (lf 38141962252)) (node (lf 17071671) (lf 31193878584) (lf 17071671) (lf 17071671)) (node (lf 60132005) (lf 16380497262640) (lf 60132005) (lf 60132005)) (lf 212301))) (node (node (node (lf 18094597) (lf 7892863572529168) (lf 18094597) (lf 18094597)) (node (lf 14103628297) (lf 34156379256) (lf 14103628297) (lf 14103628297)) (node (lf 10354461197) (lf 15964430192652) (lf 10354461197) (lf 10354461197)) (lf 124531)) (node (node (lf 7118946179815563) (lf 7260370577680408) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 20899323729936) (lf 14522128550932) (lf 20899323729936) (lf 20899323729936)) (node (lf 60951) (lf 12940775290900) (lf 60951) (lf 60951)) (lf 17557083503806)) (node (node (lf 24333593235) (lf 8738116363905064) (lf 24333593235) (lf 24333593235)) (node (lf 13081309170838) (lf 15349988228134) (lf 13081309170838) (lf 13081309170838)) (node (lf 30122813644) (lf 12254093272100) (lf 30122813644) (lf 30122813644)) (lf 207147)) (node (node (lf 7824008685366414) (lf 127096) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17480567057566) (lf 16247776925758) (lf 17480567057566) (lf 17480567057566)) (node (lf 119401) (lf 8316593774820412) (lf 119401) (lf 119401)) (lf 221527))) (node (node (node (lf 10228231) (lf 8949356815739920) (lf 10228231) (lf 10228231)) (node (lf 45176458) (lf 14525078206472) (lf 45176458) (lf 45176458)) (node (lf 11759152057322510) (lf 6696731814679564) (lf 11759152057322510) (lf 11759152057322510)) (lf 33484556981)) (node (node (lf 14041895736452) (lf 26883428376) (lf 14041895736452) (lf 14041895736452)) (node (lf 7664330261) (lf 16795911120916) (lf 7664330261) (lf 7664330261)) (node (lf 8670640303869078) (lf 8597925945964564) (lf 8670640303869078) (lf 8670640303869078)) (lf 198921)) (node (node (lf 14433815) (lf 26887622696) (lf 14433815) (lf 14433815)) (node (lf 8739121689) (lf 16246161070122) (lf 8739121689) (lf 8739121689)) (node (lf 58981) (lf 6626916315456550) (lf 58981) (lf 58981)) (lf 220469)) (node (node (lf 15418974875792) (lf 33333243956) (lf 15418974875792) (lf 15418974875792)) (node (lf 25954187937) (lf 5779876012365832) (lf 25954187937) (lf 25954187937)) (lf 65393321) (lf 201065))) (node (node (node (lf 9808650761) (lf 33323806736) (lf 9808650761) (lf 9808650761)) (node (lf 8200149541) (lf 29967282188) (lf 8200149541) (lf 8200149541)) (node (lf 59087505) (lf 6697968765270028) (lf 59087505) (lf 59087505)) (lf 66973427)) (node (node (lf 2285640201) (lf 23126890526) (lf 2285640201) (lf 2285640201)) (node (lf 15717386773) (lf 31999213678) (lf 15717386773) (lf 15717386773)) (node (lf 59093705) (lf 16378094476330) (lf 59093705) (lf 59093705)) (lf 202005)) (node (node (lf 9857679021582344) (lf 25814925356) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 32269867) (lf 32002333744) (lf 32269867) (lf 32269867)) (node (lf 27576869) (lf 6697972791801898) (lf 27576869) (lf 27576869)) (lf 211265)) (node (node (lf 15692244011652) (lf 26893914176) (lf 15692244011652) (lf 15692244011652)) (node (lf 14595962014340) (lf 11288260397064) (lf 14595962014340) (lf 14595962014340)) (lf 65918635) (lf 199029)))) (node (node (node (node (lf 75397) (lf 20438855696) (lf 75397) (lf 75397)) (node (lf 14103629349) (lf 30118297676) (lf 14103629349) (lf 14103629349)) (node (lf 61182661) (lf 6624438924614668) (lf 61182661) (lf 61182661)) (lf 66969323)) (node (node (lf 71179) (lf 8737564460603416) (lf 71179) (lf 71179)) (node (lf 12942525941900) (lf 14525079779342) (lf 12942525941900) (lf 12942525941900)) (node (lf 32939281045) (lf 12938336296974) (lf 32939281045) (lf 32939281045)) (lf 66975475)) (node (node (lf 6040083) (lf 33327476766) (lf 6040083) (lf 6040083)) (node (lf 15986880051) (lf 16385209064484) (lf 15986880051) (lf 15986880051)) (node (lf 128715) (lf 11429459545124) (lf 128715) (lf 128715)) (lf 204069)) (node (node (lf 81439) (lf 102472) (lf 81439) (lf 81439)) (node (lf 17062723127) (lf 31999188024) (lf 17062723127) (lf 17062723127)) (node (lf 27577895) (lf 16798721298480) (lf 27577895) (lf 27577895)) (lf 216399))) (node (node (node (lf 37032581) (lf 25807585296) (lf 37032581) (lf 37032581)) (node (lf 14107824649) (lf 15343269451784) (lf 14107824649) (lf 14107824649)) (node (lf 11688645605230604) (lf 5992632050796556) (lf 11688645605230604) (lf 11688645605230604)) (lf 65922739)) (node (node (lf 11805197) (lf 7260508016634904) (lf 11805197) (lf 11805197)) (node (lf 14445107) (lf 29969375252) (lf 14445107) (lf 14445107)) (node (lf 111303) (lf 8596276678510612) (lf 111303) (lf 111303)) (lf 33354305)) (node (node (lf 28628560517) (lf 7190141419416616) (lf 28628560517) (lf 28628560517)) (node (lf 16930540702870) (lf 16383598976038) (lf 16930540702870) (lf 16930540702870)) (node (lf 48671) (lf 16789594468388) (lf 48671) (lf 48671)) (lf 203057)) (node (node (lf 25946308241) (lf 24474840116) (lf 25946308241) (lf 25946308241)) (node (lf 98881) (lf 16247778498628) (lf 98881) (lf 98881)) (node (lf 6489412817325690920) (lf 8319479992864828) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 218459))) (node (node (node (lf 37556871) (lf 8738937776406544) (lf 37556871) (lf 37556871)) (node (lf 61429386) (lf 15971274248200) (lf 61429386) (lf 61429386)) (node (lf 32132402831) (lf 12938067861516) (lf 32132402831) (lf 32132402831)) (lf 17075377129652)) (node (node (lf 10611335695) (lf 8950869717981208) (lf 10611335695) (lf 10611335695)) (node (lf 7126927893) (lf 29974151206) (lf 7126927893) (lf 7126927893)) (node (lf 31765077) (lf 12941315307556) (lf 31765077) (lf 31765077)) (lf 208137)) (node (node (lf 48050839) (lf 8740315387177000) (lf 48050839) (lf 48050839)) (node (lf 8739115545) (lf 28366627888) (lf 8739115545) (lf 8739115545)) (node (lf 24342023425124) (lf 6909078489036838) (lf 24342023425124) (lf 24342023425124)) (lf 219447)) (node (node (lf 10280714513697284) (lf 26891292726) (lf 10280714513697284) (lf 10280714513697284)) (node (lf 50690208) (lf 6624300948789256) (lf 50690208) (lf 50690208)) (lf 120427) (lf 209257))) (node (node (node (lf 4758337233296296964) (lf 6766277536267288) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14645748269) (lf 15349712975884) (lf 14645748269) (lf 14645748269)) (node (lf 103057) (lf 8386818638116876) (lf 103057) (lf 103057)) (lf 64868023)) (node (node (lf 9573450028423176) (lf 34132786206) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 25414690453) (lf 15347303339044) (lf 25414690453) (lf 25414690453)) (node (lf 56988313) (lf 25274906672) (lf 56988313) (lf 56988313)) (lf 214297)) (node (node (lf 29167530633) (lf 8740315924047916) (lf 29167530633) (lf 29167530633)) (node (lf 17070645) (lf 14525357653042) (lf 17070645) (lf 17070645)) (node (lf 30722629) (lf 8386822664648746) (lf 30722629) (lf 30722629)) (lf 219457)) (node (node (lf 20217230544935) (lf 27699223616) (lf 20217230544935) (lf 20217230544935)) (node (lf 101959) (lf 11425699351560) (lf 101959) (lf 101959)) (lf 25028547102796) (lf 209269)))) (node (node (node (node (lf 19632032900) (lf 7188488930737168) (lf 19632032900) (lf 19632032900)) (node (lf 7661178377) (lf 33340059726) (lf 7661178377) (lf 7661178377)) (node (lf 61182601) (lf 8313701114325004) (lf 61182601) (lf 61182601)) (lf 34288293583)) (node (node (lf 37558923) (lf 27420301336) (lf 37558923) (lf 37558923)) (node (lf 16243074877580) (lf 15972886433806) (lf 16243074877580) (lf 16243074877580)) (node (lf 8599858840176788) (lf 13075775778830) (lf 8599858840176788) (lf 8599858840176788)) (lf 33349183)) (node (node (lf 47000211) (lf 25813876776) (lf 47000211) (lf 47000211)) (node (lf 5588619561984091174) (lf 28363481126) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 25475669) (lf 6626366291203108) (lf 25475669) (lf 25475669)) (lf 200999)) (node (node (lf 10069198377856014) (lf 33340059726) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 33324575) (lf 15971287879740) (lf 33324575) (lf 33324575)) (node (lf 64869095) (lf 6697973865543730) (lf 64869095) (lf 64869095)) (lf 214357))) (node (node (node (lf 39131781) (lf 73744) (lf 39131781) (lf 39131781)) (node (lf 31317117577) (lf 15346490689544) (lf 31317117577) (lf 31317117577)) (node (lf 58038925) (lf 6696319497816076) (lf 58038925) (lf 58038925)) (lf 13096848487663668)) (node (node (lf 4830535838627795972) (lf 7190826466705432) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 24474904210) (lf 14525081352212) (lf 24474904210) (lf 24474904210)) (node (lf 126675) (lf 16237689069588) (lf 126675) (lf 126675)) (lf 197891)) (node (node (lf 14588969297028) (lf 7050091124785192) (lf 14588969297028) (lf 14588969297028)) (node (lf 7664855577) (lf 14523744937002) (lf 7664855577) (lf 7664855577)) (node (lf 114335) (lf 8316453114640420) (lf 114335) (lf 114335)) (lf 197939)) (node (node (lf 30241272465) (lf 26890768436) (lf 30241272465) (lf 30241272465)) (node (lf 8740696625) (lf 16248993536104) (lf 8740696625) (lf 8740696625)) (node (lf 61197993) (lf 8601229849581628) (lf 61197993) (lf 61197993)) (lf 213345))) (node (node (node (lf 43851399) (lf 8950593766330384) (lf 43851399) (lf 43851399)) (node (lf 6588487181) (lf 16383591111688) (lf 6588487181) (lf 6588487181)) (node (lf 59088585) (lf 16236615327756) (lf 59088585) (lf 59088585)) (lf 17075373451444)) (node (node (lf 21378702987) (lf 8740313239693336) (lf 21378702987) (lf 21378702987)) (node (lf 8202250773) (lf 28366684210) (lf 8202250773) (lf 8202250773)) (node (lf 25473561) (lf 12941583743014) (lf 25473561) (lf 25473561)) (lf 208141)) (node (node (lf 6414433838244998) (lf 34135407656) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 5622748059043647512) (lf 28369254448) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 120551) (lf 8597928361883686) (lf 120551) (lf 120551)) (lf 205113)) (node (node (lf 30781297317) (lf 27696602166) (lf 30781297317) (lf 30781297317)) (node (lf 11406618723912196) (lf 11428943645704) (lf 11406618723912196) (lf 11406618723912196)) (lf 28087851) (lf 207213))) (node (node (node (lf 27022135943) (lf 6344752262828056) (lf 27022135943) (lf 27022135943)) (node (lf 14641547789) (lf 16246153205772) (lf 14641547789) (lf 14641547789)) (node (lf 43603) (lf 8316999649232908) (lf 43603) (lf 43603)) (lf 16271069753)) (node (node (lf 18698144585736) (lf 8949221255833630) (lf 18698144585736) (lf 18698144585736)) (node (lf 32930883221) (lf 28362960932) (lf 32930883221) (lf 32930883221)) (node (lf 63069) (lf 31985818672) (lf 63069) (lf 63069)) (lf 217373)) (node (node (lf 14863981684872) (lf 33333243956) (lf 14863981684872) (lf 14863981684872)) (node (lf 17070645) (lf 16383602121778) (lf 17070645) (lf 17070645)) (node (lf 64344805) (lf 12943168136240) (lf 64344805) (lf 64344805)) (lf 202053)) (node (node (lf 24606232199) (lf 30115151936) (lf 24606232199) (lf 24606232199)) (node (lf 15833181032070) (lf 11700577260552) (lf 15833181032070) (lf 15833181032070)) (lf 25028545517612) (lf 201607))))) (node (node (node (node (node (lf 9733) (lf 219519) (lf 9733) (lf 9733)) (node (lf 30914203270) (lf 8951013599386696) (lf 30914203270) (lf 30914203270)) (node (lf 11547632701049924) (lf 12937530994696) (lf 11547632701049924) (lf 11547632701049924)) (lf 62233261)) (node (node (lf 27022144137) (lf 8737289582694424) (lf 27022144137) (lf 27022144137)) (node (lf 25412589197) (lf 15346492262414) (lf 25412589197) (lf 25412589197)) (node (lf 15727897157) (lf 21512085518) (lf 15727897157) (lf 15727897157)) (lf 33484826856)) (node (node (lf 38084233) (lf 26885001246) (lf 38084233) (lf 38084233)) (node (lf 12943601780884) (lf 15349987703844) (lf 12943601780884) (lf 12943601780884)) (node (lf 113355) (lf 32791128120) (lf 113355) (lf 113355)) (lf 215327)) (node (node (lf 21247108234) (lf 93238) (lf 21247108234) (lf 21247108234)) (node (lf 49637548) (lf 28369779768) (lf 49637548) (lf 49637548)) (node (lf 62245541) (lf 13494268229680) (lf 62245541) (lf 62245541)) (lf 213321))) (node (node (node (lf 18092549) (lf 6766963657297936) (lf 18092549) (lf 18092549)) (node (lf 14105727525) (lf 33344778336) (lf 14105727525) (lf 14105727525)) (node (lf 54367883) (lf 21511565324) (lf 54367883) (lf 54367883)) (lf 122601)) (node (node (lf 44899979) (lf 34131213336) (lf 44899979) (lf 44899979)) (node (lf 10700453749739536) (lf 28361959444) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 42567) (lf 11703824700436) (lf 42567) (lf 42567)) (lf 34290392767)) (node (node (lf 11422413333) (lf 7049266491058216) (lf 11422413333) (lf 11422413333)) (node (lf 33201942195) (lf 14525086070822) (lf 33201942195) (lf 33201942195)) (node (lf 47693) (lf 13078728564772) (lf 47693) (lf 47693)) (lf 199979)) (node (node (lf 7821947101064334) (lf 108628) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 34275683999) (lf 16795921606716) (lf 34275683999) (lf 34275683999)) (node (lf 64868007) (lf 16380497262648) (lf 64868007) (lf 64868007)) (lf 213335))) (node (node (node (lf 51726981) (lf 7049400708787216) (lf 51726981) (lf 51726981)) (node (lf 31182899336) (lf 14523736024072) (lf 31182899336) (lf 31182899336)) (node (lf 11759152057324614) (lf 11701114131468) (lf 11759152057324614) (lf 11759152057324614)) (lf 33484564149)) (node (node (lf 14038137640068) (lf 25809682456) (lf 14038137640068) (lf 14038137640068)) (node (lf 92725) (lf 16246155302932) (lf 92725) (lf 92725)) (node (lf 126663) (lf 16787446984724) (lf 126663) (lf 126663)) (lf 205711)) (node (node (lf 8139287) (lf 25813876776) (lf 8139287) (lf 8139287)) (node (lf 7664849433) (lf 14526160865322) (lf 7664849433) (lf 7664849433)) (node (lf 15491736383648) (lf 22294847526) (lf 15491736383648) (lf 15491736383648)) (lf 208179)) (node (node (lf 15418974878872) (lf 8951010915032116) (lf 15418974878872) (lf 15418974878872)) (node (lf 17070641) (lf 16799286225004) (lf 17070641) (lf 17070641)) (lf 33481411273) (lf 200035))) (node (node (node (lf 9808646663) (lf 27686640656) (lf 9808646663) (lf 9808646663)) (node (lf 8199099917) (lf 14522663326732) (lf 8199099917) (lf 8199099917)) (node (lf 59087561) (lf 15961736376332) (lf 59087561) (lf 59087561)) (lf 66974455)) (node (node (lf 14177456430726) (lf 22590017566) (lf 14177456430726) (lf 14177456430726)) (node (lf 8201194005) (lf 29982015556) (lf 8201194005) (lf 8201194005)) (node (lf 56994505) (lf 13491876431914) (lf 56994505) (lf 56994505)) (lf 216337)) (node (node (lf 9857674860046344) (lf 7190004517333036) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 16546347) (lf 31197024304) (lf 16546347) (lf 16546347)) (node (lf 28627557) (lf 6626916852327466) (lf 28627557) (lf 28627557)) (lf 219451)) (node (node (lf 12392635386500) (lf 34139077686) (lf 12392635386500) (lf 12392635386500)) (node (lf 30791801541) (lf 12940772145160) (lf 30791801541) (lf 30791801541)) (lf 65920747) (lf 205711)))) (node (node (node (node (lf 17732043541508) (lf 7188076613873680) (lf 17732043541508) (lf 17732043541508)) (node (lf 6587436581) (lf 34143796296) (lf 6587436581) (lf 6587436581)) (node (lf 61182663) (lf 8316449356544008) (lf 61182663) (lf 61182663)) (lf 17074804303)) (node (node (lf 7048439726935172) (lf 6415395885439000) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31859235493) (lf 14523737596942) (lf 31859235493) (lf 31859235493)) (node (lf 6128138514200037396) (lf 6626088460504078) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 33484296408)) (node (node (lf 42279565) (lf 27690310686) (lf 42279565) (lf 42279565)) (node (lf 16792832788628) (lf 16246159497252) (lf 16792832788628) (lf 16792832788628)) (node (lf 108235) (lf 16380510395452) (lf 108235) (lf 108235)) (lf 198949)) (node (node (lf 38141982740) (lf 34141699136) (lf 38141982740) (lf 38141982740)) (node (lf 17071647) (lf 31197024312) (lf 17071647) (lf 17071647)) (node (lf 8601235784829092) (lf 16792815695920) (lf 8601235784829092) (lf 8601235784829092)) (lf 216397))) (node (node (node (lf 9710085) (lf 8737288508952592) (lf 9710085) (lf 9710085)) (node (lf 7663276553) (lf 28364553770) (lf 7663276553) (lf 7663276553)) (node (lf 14649952781) (lf 16239308101644) (lf 14649952781) (lf 14649952781)) (lf 30729779)) (node (node (lf 72205) (lf 7471476811786264) (lf 72205) (lf 72205)) (node (lf 20899323727888) (lf 14522665423892) (lf 20899323727888) (lf 20899323727888)) (node (lf 6165082517612825622) (lf 6274108103346196) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 17556546632894)) (node (node (lf 28628560531) (lf 24203257896) (lf 28628560531) (lf 28628560531)) (node (lf 16930540709030) (lf 14526159816742) (lf 16930540709030) (lf 16930540709030)) (node (lf 49759) (lf 8597240898675748) (lf 49759) (lf 49759)) (lf 208171)) (node (node (lf 21650813585) (lf 34156379256) (lf 21650813585) (lf 21650813585)) (node (lf 34141732510) (lf 16383605267518) (lf 34141732510) (lf 34141732510)) (node (lf 16267907625) (lf 8176268602279996) (lf 16267907625) (lf 16267907625)) (lf 210267))) (node (node (node (lf 10231303) (lf 7050087903559696) (lf 10231303) (lf 10231303)) (node (lf 61429931) (lf 15349711927304) (lf 61429931) (lf 61429931)) (node (lf 62758599) (lf 8174475453420556) (lf 62758599) (lf 62758599)) (lf 33484548789)) (node (node (lf 14041896524420) (lf 7473126079240216) (lf 14041896524420) (lf 14041896524420)) (node (lf 15718443571) (lf 28363014180) (lf 15718443571) (lf 15718443571)) (node (lf 111193) (lf 11704364717092) (lf 111193) (lf 111193)) (lf 200969)) (node (node (lf 40185491) (lf 7473128226723880) (lf 40185491) (lf 40185491)) (node (lf 16257413685) (lf 16383600024618) (lf 16257413685) (lf 16257413685)) (node (lf 54887) (lf 12941557526566) (lf 54887) (lf 54887)) (lf 210231)) (node (node (lf 84517) (lf 34138553396) (lf 84517) (lf 84517)) (node (lf 50691260) (lf 5990982246471688) (lf 50691260) (lf 50691260)) (lf 61182633) (lf 202089))) (node (node (node (lf 9808654857) (lf 34129116176) (lf 9808654857) (lf 9808654857)) (node (lf 6588484109) (lf 12938073896972) (lf 6588484109) (lf 6588484109)) (node (lf 105105) (lf 6909074999375884) (lf 105105) (lf 105105)) (lf 64874167)) (node (node (lf 6581132813) (lf 25811255326) (lf 6581132813) (lf 6581132813)) (node (lf 5552520258781471764) (lf 14522132745252) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 65389273) (lf 16790411339818) (lf 65389273) (lf 65389273)) (lf 205077)) (node (node (lf 21649239689) (lf 7473128763594796) (lf 21649239689) (lf 21649239689)) (node (lf 21594306541618) (lf 32807643184) (lf 21594306541618) (lf 21594306541618)) (node (lf 30726757) (lf 6909079025907754) (lf 30726757) (lf 30726757)) (lf 213313)) (node (node (lf 15692245060228) (lf 8739768852584512) (lf 15692245060228) (lf 15692245060228)) (node (lf 15695473642116) (lf 11288262494216) (lf 15695473642116) (lf 15695473642116)) (lf 61707947) (lf 200053)))) (node (node (node (node (lf 71303) (lf 8947295231422480) (lf 71303) (lf 71303)) (node (lf 7663276583) (lf 33339535436) (lf 7663276583) (lf 7663276583)) (node (lf 52791945) (lf 11015017211916) (lf 52791945) (lf 52791945)) (lf 62772943)) (node (node (lf 3938827) (lf 24199063576) (lf 3938827) (lf 3938827)) (node (lf 16243074880676) (lf 14525348215822) (lf 16243074880676) (lf 16243074880676)) (node (lf 8600134121530564) (lf 13075775774734) (lf 8600134121530564) (lf 8600134121530564)) (lf 66975467)) (node (node (lf 13380115) (lf 34132786206) (lf 13380115) (lf 13380115)) (node (lf 8470687271) (lf 16795915315236) (lf 8470687271) (lf 8470687271)) (node (lf 128667) (lf 6626091413294116) (lf 128667) (lf 128667)) (lf 207141)) (node (node (lf 19666394950670) (lf 33339535436) (lf 19666394950670) (lf 19666394950670)) (node (lf 17062723103) (lf 32804497464) (lf 17062723103) (lf 17062723103)) (node (lf 29150759) (lf 16799258171440) (lf 29150759) (lf 29150759)) (lf 221519))) (node (node (node (lf 39129733) (lf 27418204176) (lf 39129733) (lf 39129733)) (node (lf 22726658697) (lf 15343537888264) (lf 22726658697) (lf 22726658697)) (node (lf 53843597) (lf 11288797267980) (lf 53843597) (lf 53843597)) (lf 8813030826419378)) (node (node (lf 20193805) (lf 7471614250740760) (lf 20193805) (lf 20193805)) (node (lf 15449482771) (lf 14523739169812) (lf 15449482771) (lf 15449482771)) (node (lf 126681) (lf 6626089265810452) (lf 126681) (lf 126681)) (lf 33342017)) (node (node (lf 28635902613) (lf 7471616398224424) (lf 28635902613) (lf 28635902613)) (node (lf 8668436843023510) (lf 16795915839526) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 115423) (lf 6697971986495524) (lf 115423) (lf 115423)) (lf 204081)) (node (node (lf 30241275537) (lf 8738942608244788) (lf 30241275537) (lf 30241275537)) (node (lf 8740698681) (lf 16383606840388) (lf 8740698681) (lf 8740698681)) (node (lf 12674634408824872) (lf 8389848737566780) (lf 12674634408824872) (lf 12674634408824872)) (lf 221531))) (node (node (node (lf 39654023) (lf 25807585296) (lf 39654023) (lf 39654023)) (node (lf 88621) (lf 15972884860936) (lf 88621) (lf 88621)) (node (lf 8389164117101710) (lf 13075507339276) (lf 8389164117101710) (lf 8389164117101710)) (lf 17075377121460)) (node (node (lf 10611334663) (lf 8739900922829848) (lf 10611334663) (lf 10611334663)) (node (lf 15717393957) (lf 28364587050) (lf 15717393957) (lf 15717393957)) (node (lf 23374361) (lf 15964972306468) (lf 23374361) (lf 23374361)) (lf 199949)) (node (node (lf 48049811) (lf 28498241576) (lf 48049811) (lf 48049811)) (node (lf 16257413673) (lf 29977240624) (lf 16257413673) (lf 16257413673)) (node (lf 118501) (lf 8175715893671974) (lf 118501) (lf 118501)) (lf 198969)) (node (node (lf 10280715587439108) (lf 8950598866604086) (lf 10280715587439108) (lf 10280715587439108)) (node (lf 100933) (lf 6694669693491208) (lf 100933) (lf 100933)) (lf 29153899) (lf 199021))) (node (node (node (lf 4758337233298133510) (lf 21246262296) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 14642600461) (lf 13075512851468) (lf 14642600461) (lf 14642600461)) (node (lf 115345) (lf 8597924872222732) (lf 115345) (lf 115345)) (lf 127609)) (node (node (lf 18693983049736) (lf 6415946446563358) (lf 18693983049736) (lf 18693983049736)) (node (lf 32932981427) (lf 29973569572) (lf 32932981427) (lf 32932981427)) (node (lf 65385113) (lf 26348652592) (lf 65385113) (lf 65385113)) (lf 211229)) (node (node (lf 11015690987656) (lf 26890768436) (lf 11015690987656) (lf 11015690987656)) (node (lf 33341) (lf 14526162962482) (lf 33341) (lf 33341)) (node (lf 30722597) (lf 8597928898754602) (lf 30722597) (lf 30722597)) (lf 222127)) (node (node (lf 20217226874374) (lf 7895893671979072) (lf 20217226874374) (lf 20217226874374)) (node (lf 20746823) (lf 11425701448712) (lf 20746823) (lf 20746823)) (lf 25028547102764) (lf 203659)))) (node (node (node (node (lf 68101) (lf 21244165136) (lf 68101) (lf 68101)) (node (lf 14107824679) (lf 34145369166) (lf 14107824679) (lf 14107824679)) (node (lf 8177644761352328) (lf 11291505739788) (lf 8177644761352328) (lf 8177644761352328)) (lf 34288291535)) (node (node (lf 40704651) (lf 27688737816) (lf 40704651) (lf 40704651)) (node (lf 8737020457) (lf 16246153730062) (lf 8737020457) (lf 8737020457)) (node (lf 8600133718083732) (lf 6909075267811342) (lf 8600133718083732) (lf 8600133718083732)) (lf 6885977045520137278)) (node (node (lf 76309) (lf 26887622696) (lf 76309) (lf 76309)) (node (lf 5588619561984091158) (lf 29974093862) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 25475661) (lf 6696735035905060) (lf 25475661) (lf 25475661)) (lf 202023)) (node (node (lf 25677872795) (lf 105550) (lf 25677872795) (lf 25677872795)) (node (lf 17062194719) (lf 15972898492476) (lf 17062194719) (lf 17062194719)) (node (lf 61198023) (lf 13081949796408) (lf 61198023) (lf 61198023)) (lf 217429))) (node (node (node (lf 43326085) (lf 34129116176) (lf 43326085) (lf 43326085)) (node (lf 22726396040) (lf 14522125405192) (lf 22726396040) (lf 22726396040)) (node (lf 62233229) (lf 8314800625960972) (lf 62233229) (lf 62233229)) (lf 6705586425683814452)) (node (node (lf 23257750155) (lf 7261195211407384) (lf 23257750155) (lf 23257750155)) (node (lf 32528492723) (lf 14525349788692) (lf 32528492723) (lf 32528492723)) (node (lf 108183) (lf 12251945788436) (lf 108183) (lf 108183)) (lf 199555)) (node (node (lf 14592728181394) (lf 7190828614189096) (lf 14592728181394) (lf 14592728181394)) (node (lf 16255315509) (lf 28364533802) (lf 16255315509) (lf 16255315509)) (node (lf 115297) (lf 8386821859342372) (lf 115297) (lf 115297)) (lf 199987)) (node (node (lf 30249665177) (lf 8739767241971764) (lf 30249665177) (lf 30249665177)) (node (lf 17071673) (lf 16386429344872) (lf 17071673) (lf 17071673)) (lf 33481412297) (lf 215393))) (node (node (node (lf 52240007) (lf 7895337473710096) (lf 52240007) (lf 52240007)) (node (lf 14642600491) (lf 16795907975176) (lf 14642600491) (lf 14642600491)) (node (lf 106185) (lf 16786373238796) (lf 106185) (lf 106185)) (lf 33354359)) (node (node (lf 10877042234502) (lf 28494047256) (lf 10877042234502) (lf 10877042234502)) (node (lf 15719494197) (lf 55394360) (lf 15719494197) (lf 15719494197)) (node (lf 31765065) (lf 22858981418) (lf 31765065) (lf 31765065)) (lf 197903)) (node (node (lf 78361) (lf 24472742956) (lf 78361) (lf 78361)) (node (lf 5624718865320142888) (lf 29979867184) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 124647) (lf 22831718442) (lf 124647) (lf 124647)) (lf 208185)) (node (node (lf 24337795717) (lf 8951011183467574) (lf 24337795717) (lf 24337795717)) (node (lf 11406619797654020) (lf 11703821554696) (lf 11406619797654020) (lf 11406619797654020)) (lf 62773995) (lf 209261))) (node (node (node (lf 20573393541) (lf 6766964731039768) (lf 20573393541) (lf 20573393541)) (node (lf 14645746189) (lf 16797519636492) (lf 14645746189) (lf 14645746189)) (node (lf 109267) (lf 8598474628040716) (lf 109267) (lf 109267)) (lf 31773241)) (node (node (lf 19499129481) (lf 7260508821941278) (lf 19499129481) (lf 19499129481)) (node (lf 25414683285) (lf 29973573668) (lf 25414683285) (lf 25414683285)) (node (lf 42571) (lf 32791128112) (lf 42571) (lf 42571)) (lf 218397)) (node (node (lf 14864921996424) (lf 92212) (lf 14864921996424) (lf 14864921996424)) (node (lf 17070637) (lf 16795918985266) (lf 17070637) (lf 17070637)) (node (lf 61196997) (lf 25248690224) (lf 61196997) (lf 61196997)) (lf 204101)) (node (node (lf 31052354215) (lf 33336389696) (lf 31052354215) (lf 31052354215)) (node (lf 102985) (lf 6626362533106696) (lf 102985) (lf 102985)) (lf 62248621) (lf 213919))))) (node (node (node (node (node (lf 5639) (lf 205185) (lf 5639) (lf 5639)) (node (lf 15829951401606) (lf 28506630216) (lf 15829951401606) (lf 15829951401606)) (node (lf 11546531175368712) (lf 15961199505416) (lf 11546531175368712) (lf 11546531175368712)) (lf 31869737645)) (node (node (lf 5921439234722948) (lf 22588444696) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 31859235499) (lf 14522126978062) (lf 31859235499) (lf 31859235499)) (node (lf 15727897109) (lf 12940773718030) (lf 15727897109) (lf 15727897109)) (lf 33484826840)) (node (node (lf 42279567) (lf 8950595645378590) (lf 42279567) (lf 42279567)) (node (lf 16792832795812) (lf 14526159292452) (lf 16792832795812) (lf 16792832795812)) (node (lf 128733) (lf 13081975487548) (lf 128733) (lf 128733)) (lf 217375)) (node (node (lf 16001549) (lf 27699223616) (lf 16001549) (lf 16001549)) (node (lf 25819441324) (lf 29980392504) (lf 25819441324) (lf 25819441324)) (node (lf 64342725) (lf 15968178829360) (lf 64342725) (lf 64342725)) (lf 214345))) (node (node (node (lf 5511685) (lf 7189176125509648) (lf 5511685) (lf 5511685)) (node (lf 7661177353) (lf 8953903038656608) (lf 7661177353) (lf 7661177353)) (node (lf 16108059989642) (lf 12940773193740) (lf 16108059989642) (lf 16108059989642)) (lf 121577)) (node (node (lf 44906123) (lf 6415945641256984) (lf 44906123) (lf 44906123)) (node (lf 20899323729960) (lf 14521860114452) (lf 20899323729960) (lf 20899323729960)) (node (lf 42519) (lf 21513658388) (lf 42519) (lf 42519)) (lf 17557085609182)) (node (node (lf 22309397) (lf 7260372725164072) (lf 22309397) (lf 22309397)) (node (lf 25683644055) (lf 15349719791654) (lf 25683644055) (lf 25683644055)) (node (lf 59095765) (lf 15964957597732) (lf 59095765) (lf 59095765)) (lf 203051)) (node (node (lf 7824008820896918) (lf 34146942036) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 25819966622) (lf 15972899016766) (lf 25819966622) (lf 25819966622)) (node (lf 60657319) (lf 16792815695928) (lf 60657319) (lf 60657319)) (lf 214359))) (node (node (node (lf 69127) (lf 7190138198191120) (lf 69127) (lf 69127)) (node (lf 87595) (lf 28355620872) (lf 87595) (lf 87595)) (node (lf 11758050531118094) (lf 11701116228620) (lf 11758050531118094) (lf 11758050531118094)) (lf 32947153589)) (node (node (lf 7189451020506244) (lf 7472851201331224) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 8202250803) (lf 16247765915668) (lf 8202250803) (lf 8202250803)) (node (lf 102039) (lf 6909076073117716) (lf 102039) (lf 102039)) (lf 206083)) (node (node (lf 14430743) (lf 7472853348814888) (lf 14430743) (lf 14430743)) (node (lf 16255315481) (lf 15350794586154) (lf 16255315481) (lf 16255315481)) (node (lf 52837) (lf 12941557522470) (lf 52837) (lf 52837)) (lf 212277)) (node (node (lf 15418974878864) (lf 8740316997789748) (lf 15418974878864) (lf 15418974878864)) (node (lf 17068593) (lf 16799551514734) (lf 17068593) (lf 17068593)) (lf 33481411241) (lf 202083))) (node (node (node (lf 5509489161) (lf 28491950096) (lf 5509489161) (lf 5509489161)) (node (lf 14645746219) (lf 28356665356) (lf 14645746219) (lf 14645746219)) (node (lf 105161) (lf 16236615331852) (lf 105161) (lf 105161)) (lf 65400551)) (node (node (lf 14177456166022) (lf 22590017566) (lf 14177456166022) (lf 14177456166022)) (node (lf 15719492133) (lf 31197053032) (lf 15719492133) (lf 15719492133)) (node (lf 65385173) (lf 15965777612842) (lf 65385173) (lf 65385173)) (lf 220433)) (node (node (lf 9857679021583380) (lf 7471479496140844) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 16016939) (lf 31730751536) (lf 16016939) (lf 16016939)) (node (lf 30724709) (lf 12942094397482) (lf 30724709) (lf 30724709)) (lf 220475)) (node (node (lf 15692245061797) (lf 7895069038252096) (lf 15692245061797) (lf 15692245061797)) (node (lf 28642216581) (lf 16789062871048) (lf 28642216581) (lf 28642216581)) (lf 62772939) (lf 209263)))) (node (node (node (node (lf 69253) (lf 7469551592681488) (lf 69253) (lf 69253)) (node (lf 7661178405) (lf 27702369356) (lf 7661178405) (lf 7661178405)) (node (lf 52792969) (lf 8386818101245960) (lf 52792969) (lf 52792969)) (lf 25168269071462)) (node (node (lf 7048439728771718) (lf 7189452077160472) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 31855037069) (lf 28357193742) (lf 31855037069) (lf 31855037069)) (node (lf 6128983214411523092) (lf 6626363338413070) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 128635)) (node (node (lf 42279561) (lf 28495620126) (lf 42279561) (lf 42279561)) (node (lf 93751) (lf 16247770109988) (lf 93751) (lf 93751)) (node (lf 128723) (lf 16792827258940) (lf 128723) (lf 128723)) (lf 199973)) (node (node (lf 38141982732) (lf 27701320776) (lf 38141982732) (lf 38141982732)) (node (lf 33325631) (lf 31730751544) (lf 33325631) (lf 33325631)) (node (lf 118375) (lf 13494536666160) (lf 118375) (lf 118375)) (lf 210255))) (node (node (node (lf 18098693) (lf 22586347536) (lf 18098693) (lf 18098693)) (node (lf 14107828777) (lf 31999188063) (lf 14107828777) (lf 14107828777)) (node (lf 11687544079550476) (lf 16376747056140) (lf 11687544079550476) (lf 11687544079550476)) (lf 64349875)) (node (node (lf 4463115) (lf 8738114216421400) (lf 4463115) (lf 4463115)) (node (lf 10700453749739536) (lf 15347299144724) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 111315) (lf 11289873106964) (lf 111315) (lf 111315)) (lf 8989227831901374)) (node (node (lf 28635900563) (lf 6767928951204904) (lf 28635900563) (lf 28635900563)) (node (lf 16930540709014) (lf 15971282112550) (lf 16930540709014) (lf 16930540709014)) (node (lf 48719) (lf 12941289091108) (lf 48719) (lf 48719)) (lf 198961)) (node (node (lf 25946308249) (lf 130174) (lf 25946308249) (lf 25946308249)) (node (lf 17480567057566) (lf 15971289976900) (lf 17480567057566) (lf 17480567057566)) (node (lf 12674634408839208) (lf 8317006091683900) (lf 12674634408839208) (lf 12674634408839208)) (lf 212315))) (node (node (node (lf 10235399) (lf 7190825392963600) (lf 10235399) (lf 10235399)) (node (lf 31452124810) (lf 15349980363784) (lf 31452124810) (lf 31452124810)) (node (lf 54365839) (lf 8315212942824460) (lf 54365839) (lf 54365839)) (lf 32943483573)) (node (node (lf 73231) (lf 7895338547451928) (lf 73231) (lf 73231)) (node (lf 8201201189) (lf 29973626916) (lf 8201201189) (lf 8201201189)) (node (lf 25473621) (lf 22053675044) (lf 25473621) (lf 25473621)) (lf 201993)) (node (node (lf 41759383) (lf 8739765631359016) (lf 41759383) (lf 41759383)) (node (lf 7664325145) (lf 16795916888106) (lf 7664325145) (lf 7664325145)) (node (lf 58983) (lf 15965226037286) (lf 58983) (lf 58983)) (lf 213303)) (node (node (lf 10277415978813956) (lf 7050093003833398) (lf 10277415978813956) (lf 10277415978813956)) (node (lf 25953925280) (lf 9638992943112) (lf 25953925280) (lf 25953925280)) (lf 33481396905) (lf 204137))) (node (node (node (lf 4757210232804084740) (lf 21246262296) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14642600485) (lf 14525079255052) (lf 14642600485) (lf 14642600485)) (node (lf 115401) (lf 8175712404011020) (lf 115401) (lf 115401)) (lf 66973415)) (node (node (lf 6581132809) (lf 33327476766) (lf 6581132809) (lf 6581132809)) (node (lf 5552520258781464596) (lf 15346766466084) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 59093657) (lf 23932724272) (lf 59093657) (lf 59093657)) (lf 211225)) (node (node (lf 21649238665) (lf 8739766168229932) (lf 21649238665) (lf 21649238665)) (node (lf 21594306541610) (lf 28366630962) (lf 21594306541610) (lf 21594306541610)) (node (lf 28625477) (lf 8175716430542890) (lf 28625477) (lf 28625477)) (lf 215361)) (node (node (lf 85543) (lf 27430787136) (lf 85543) (lf 85543)) (node (lf 15696547383940) (lf 6625950216243208) (lf 15696547383940) (lf 15696547383940)) (lf 8812479994762410) (lf 202101)))) (node (node (node (node (lf 75399) (lf 21244165136) (lf 75399) (lf 75399)) (node (lf 6587436553) (lf 34144844876) (lf 6587436553) (lf 6587436553)) (node (lf 31325522569) (lf 10189285632012) (lf 31325522569) (lf 31325522569)) (lf 66969319)) (node (node (lf 11278859) (lf 25809682456) (lf 11278859) (lf 11278859)) (node (lf 16241060825228) (lf 14526153525262) (lf 16241060825228) (lf 16241060825228)) (node (lf 7755433910044820) (lf 15962004807694) (lf 7755433910044820) (lf 7755433910044820)) (lf 130687)) (node (node (lf 39660179) (lf 23129511976) (lf 39660179) (lf 39660179)) (node (lf 15986880039) (lf 16797525927972) (lf 15986880039) (lf 15986880039)) (node (lf 8811378329097370) (lf 8174203796737060) (lf 8811378329097370) (lf 8811378329097370)) (lf 208165)) (node (node (lf 19666403081750) (lf 104524) (lf 19666403081750) (lf 19666403081750)) (node (lf 16543263) (lf 15349993995324) (lf 16543263) (lf 16543263)) (node (lf 27037223) (lf 12943168139314) (lf 27037223) (lf 27037223)) (lf 211285))) (node (node (node (lf 43324037) (lf 30102568976) (lf 43324037) (lf 43324037)) (node (lf 31317118629) (lf 14519709476872) (lf 31317118629) (lf 31317118629)) (node (lf 62233285) (lf 11288799365132) (lf 62233285) (lf 62233285)) (lf 125557)) (node (node (lf 10346570253) (lf 24467500056) (lf 10346570253) (lf 10346570253)) (node (lf 10774259140945426) (lf 28358766612) (lf 10774259140945426) (lf 10774259140945426)) (node (lf 111255) (lf 11702187873300) (lf 111255) (lf 111255)) (lf 31769153)) (node (node (lf 28635900549) (lf 24471694376) (lf 28635900549) (lf 28635900549)) (node (lf 8739122741) (lf 28364529706) (lf 8739122741) (lf 8739122741)) (node (lf 114383) (lf 6909078220601380) (lf 114383) (lf 114383)) (lf 207153)) (node (node (lf 30249665183) (lf 25817022516) (lf 30249665183) (lf 30249665183)) (node (lf 8740698673) (lf 16795923703876) (lf 8740698673) (lf 8740698673)) (node (lf 12674634408300584) (lf 8600954971672636) (lf 12674634408300584) (lf 12674634408300584)) (lf 207763))) (node (node (node (lf 43848327) (lf 7472850127589392) (lf 43848327) (lf 43848327)) (node (lf 6588487205) (lf 16246152157192) (lf 6588487205) (lf 6588487205)) (node (lf 59088589) (lf 13487825772556) (lf 59088589) (lf 59088589)) (lf 8742593090398388)) (node (node (lf 9501844199707654) (lf 27688737816) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 15717393941) (lf 29975199786) (lf 15717393941) (lf 15717393941)) (node (lf 25473609) (lf 16239850215460) (lf 25473609) (lf 25473609)) (lf 203021)) (node (node (lf 48053911) (lf 30108860456) (lf 48053911) (lf 48053911)) (node (lf 16257413657) (lf 55341104) (lf 16257413657) (lf 16257413657)) (node (lf 120549) (lf 8316453383075878) (lf 120549) (lf 120549)) (lf 201017)) (node (node (lf 10280715588487684) (lf 27428165686) (lf 10280715588487684) (lf 10280715588487684)) (node (lf 11428729413) (lf 8383519566338056) (lf 11428729413) (lf 11428729413)) (lf 28628523) (lf 200045))) (node (node (node (lf 4758337233298133508) (lf 8947708622027800) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 8199096845) (lf 15350786721804) (lf 8199096845) (lf 8199096845)) (node (lf 15420865220752) (lf 6909212438330380) (lf 15420865220752) (lf 15420865220752)) (lf 31779433)) (node (node (lf 18698144586764) (lf 7260371382986782) (lf 18698144586764) (lf 18698144586764)) (node (lf 24340417173) (lf 14523743364132) (lf 24340417173) (lf 24340417173)) (node (lf 47699) (lf 31180509232) (lf 47699) (lf 47699)) (lf 212253)) (node (node (lf 7610840062175368) (lf 27427641396) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 31285) (lf 15971285258290) (lf 31285) (lf 31285)) (node (lf 26511909) (lf 8316591358901290) (lf 26511909) (lf 26511909)) (lf 198981)) (node (node (lf 10351222039006726) (lf 28504533056) (lf 10351222039006726) (lf 10351222039006726)) (node (lf 54366919) (lf 6626087655197704) (lf 54366919) (lf 54366919)) (lf 12814616116631596) (lf 215971)))) (node (node (node (node (lf 3412485) (lf 22586347536) (lf 3412485) (lf 3412485)) (node (lf 14103629321) (lf 30120394836) (lf 14103629321) (lf 14103629321)) (node (lf 20748875) (lf 11703822603276) (lf 20748875) (lf 20748875)) (lf 17486886587598)) (node (node (lf 44898955) (lf 28494047256) (lf 44898955) (lf 44898955)) (node (lf 6588486161) (lf 16383592684558) (lf 6588486161) (lf 6588486161)) (node (lf 45639) (lf 8175712672446478) (lf 45639) (lf 45639)) (lf 34291445487)) (node (node (lf 22293011) (lf 27692932136) (lf 22293011) (lf 22293011)) (node (lf 5588619561984085014) (lf 14523743888422) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 49757) (lf 8315216164049956) (lf 49757) (lf 49757)) (lf 204071)) (node (node (lf 25677872791) (lf 34145369166) (lf 25677872791) (lf 25677872791)) (node (lf 25954184863) (lf 16246165788732) (lf 25954184863) (lf 25954184863)) (node (lf 61197991) (lf 13494268229688) (lf 61197991) (lf 61197991)) (lf 218453))) (node (node (node (lf 51714693) (lf 6767788291024912) (lf 51714693) (lf 51714693)) (node (lf 31182900388) (lf 14522662278152) (lf 31182900388) (lf 31182900388)) (node (lf 31863442061) (lf 5992769489751052) (lf 31863442061) (lf 31863442061)) (lf 13096641922902068)) (node (node (lf 27560057483) (lf 7472301445513240) (lf 27560057483) (lf 27560057483)) (node (lf 16654588274322) (lf 14526155098132) (lf 16654588274322) (lf 16654588274322)) (node (lf 114375) (lf 8597238751192084) (lf 114375) (lf 114375)) (lf 201607)) (node (node (lf 14592727393412) (lf 7472303592996904) (lf 14592727393412) (lf 14592727393412)) (node (lf 8739122729) (lf 14525087119402) (lf 8739122729) (lf 8739122729)) (node (lf 24202299619416) (lf 8597928093448228) (lf 24202299619416) (lf 24202299619416)) (lf 202035)) (node (node (lf 30249665169) (lf 27427641396) (lf 30249665169) (lf 30249665169)) (node (lf 17071665) (lf 16798746208360) (lf 17071665) (lf 17071665)) (lf 33481412265) (lf 220075))) (node (node (node (lf 43855495) (lf 8739762410133520) (lf 43855495) (lf 43855495)) (node (lf 8199099941) (lf 15344344246284) (lf 8199099941) (lf 8199099941)) (node (lf 115407) (lf 6626912825795596) (lf 115407) (lf 115407)) (lf 31780407)) (node (node (lf 7258857692533894) (lf 30104666136) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 7664323093) (lf 58540088) (lf 7664323093) (lf 7664323093)) (node (lf 23368217) (lf 12254925841450) (lf 23368217) (lf 23368217)) (lf 206095)) (node (node (lf 7656975881) (lf 28499290156) (lf 7656975881) (lf 7656975881)) (node (lf 5624718383880622104) (lf 29980392496) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 124651) (lf 12942094393386) (lf 124651) (lf 124651)) (lf 210235)) (node (node (lf 30783394469) (lf 28501911606) (lf 30783394469) (lf 30783394469)) (node (lf 11406619798702596) (lf 21510512648) (lf 11406619798702596) (lf 11406619798702596)) (lf 65919723) (lf 197999))) (node (node (node (lf 22722978441) (lf 7189177199251480) (lf 22722978441) (lf 22722978441)) (node (lf 25412589221) (lf 14519711049742) (lf 25412589221) (lf 25412589221)) (node (lf 124627) (lf 8600948529221644) (lf 124627) (lf 124627)) (lf 33485089513)) (node (node (lf 21647138445) (lf 24469072926) (lf 21647138445) (lf 21647138445)) (node (lf 32932981413) (lf 14525085546532) (lf 32932981413) (lf 32932981413)) (node (lf 12182189159523402) (lf 12943194355762) (lf 12182189159523402) (lf 12182189159523402)) (lf 220445)) (node (node (lf 14864921995400) (lf 34138553396) (lf 14864921995400) (lf 14864921995400)) (node (lf 25953659565) (lf 25254721592) (lf 25953659565) (lf 25953659565)) (node (lf 61196965) (lf 31165804592) (lf 61196965) (lf 61196965)) (lf 206149)) (node (node (lf 31052353159) (lf 34141699136) (lf 31052353159) (lf 31052353159)) (node (lf 9816541705) (lf 18268315656) (lf 9816541705) (lf 9816541705)) (lf 31871310509) (lf 210303))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b05e530a282cd6e0ca661ce9b81793c0820f4410304082e9371cdee3714f3f3df8f3d373ceea3734f1f4008f1d0b5c06606142c70b589460b15e0f29a83627835e4b3798edd791c8f6269824e31c8a4624747c323e87c174dc8fa74d4b5b2d689ba03587ea2045e0725b8992343425726a9e0506dc29e29d835a0d282fa0bc81b60955ba36a484666e842570959e21790c2460c6493323e893178fddc60b35e3b1bb82420c65e3705a8315196c24e2918c7275d465719589921965e330a989d20bc5e2f29a9e0d78ac8a20715da32848a027685e270409bbd788c0fa03c8035787c63a786c6da3a7ce9e785cffa3b05e1323d87ae2454e9b4008e99783c9de2a24f474008f462565e0b3358cde2b04f273f48f25781c2460b35b8b32f867a6e25e0315982fd24cc26a24c5dff3348d0d77ec9520b25df703482c977ccafe0f34a7f26b8a7d734c8fa7344e173ba8e153a8cfee3a85def3de8de73fb8de577accce3318ac13f7cfea3f75dab29c87460d38a2a3544e0376a8e01779c9b62969b960cb5de334a8d262b05ddf23f8d2631a5ddb2968a7d775c8fa294893124ac8fa24c47c31f08929774c8fa24a5dcf1ba8319772c31a771cdee3785d530a29d520cb5b976e582cd048c28a761411f047801e0485d6f2e09d6d770cc8a3258ac176fc24675dc8f675d5dbb1599b3576dcc2676ccc2e2b05daf27a82f176ad0023dc5da729d873e768c2ae0d35d9f27a9d69762ca6a76243070c181b60d25d7f26a88f675f5d9b3df8ee5765ccd2764c9e22e48d153ffd0023ff5d8f0758315762c9ce2938a89761ca661c6832d760c8163cccf323c2cffa3c24f373fb8f35401cffa4015d7f24782ce75ecf323fe8de175dc91e75ccf363fb8df20c65d6f3328a722dc8ac234a8c263535d6b0a982f1759c8fa3248bca2b05d633df8e1137bcffa37b5d5f0a99d5b338865d755db86754c31a753ce024008de9752ccca751cc9a750c9ce3435d3f26d8a7d74ec0620e95d3729487c224b5d3304f9be538cc0e238c8ff23655d2f2d38b4a2655d2b3388d51749cace33b8b5d364cb4e3645d232ad9d1f02b8409746cae22fb5d171df854d392ce4a3fd8e621555d132c3892632d5d0f3878ff63988551742c8522fb5d072788d0d128cbc604f85121285c577158e1d733c62a2ca9ccd740cb3e7285cff33e8b5d066c14e28b419306480220665cfb27a82f573dcb462f49c0a1045cf32168bed73bcb0e3295ceb2ec9cd9738c09a73883ea2a38a9a739c3a27319cd9738ce3238d8ff23fd8e1a39283a22a49cd9737c23617d9bf93abcad633e83a21ae8e1e3fd8ead736c1321245cd70d0874d734ca4e24c5ccf10783e5732c85a1ef5cc77078e193bfcf6e3bf5cc324487b972fcab62af841200b858572ec02a00c84122ae858572dcaea17383a172ccbaa2fa5caf272899572ac086249827d3f9cbfa2b04d93030840d2f3c0862f34d1b3648fe5342cd0a25a8d19729ce663e6cfea3e65ca302d841136acff636a5c9f39388a66f54d7735d8019726c0b61279c972ad8411724c1da1525c8f38c8ff23978549722cbc61274d7f2f58a2d2f9cd7e3eb8be5721cfea3ec5c83711855971fc87e1f85c7b2b989121ef5c7702085fa0f65c7333d8b6971bc4aa3048ae6244885235e87bd39dcff239d5c6b0308995719ccf231d4efb3be8fe33f28fe1718cbea717c54e7158fad362cbc63044d7b08a8c5a3bb8efa35e8d8a39d8dda3f8856e31e868e0945c4f2eb812e2169c4d716c0b61025c573fd8e61714c402101802a2ad84a5713dbe21244fbb3648fb96ffcff238c4e3b0228b160f54d832149bfd229cd8238e40bb02e88a62d087f5391ce4635e8e5e1535c4b1539c4738c8ff23975c43397855170fc78a1535c3b1dd854d70dce3670ccff63925c2f00780221029c2b2ad849d3a0cd8a3a05c270228b161f65c230228b161f75c1f3fc8e4539ecff639e5c1b004808e15b861e1035c0f10e86227035c176f59c1338c8d7a3e48b5d703dbc6004856d702c02a1275c073ed8db33db8db1700cfea3bd5bff3ea8bed6fecc5e1605bf70228b160f45bf324491216fbcfb2388cfea3885beb2b8805a0eb4f8f3608f8e2a95be72f4849d6f8cbee3918ff23ea5bdf2c88b5d6f6c85a4f65bd702683e9370cdc2072d00238041c7071802a0725bd30258b260fa5bcf0528bc61295bcb29a88fa27189955b1ca6a2768a895b0d6c65b089956f1cb260fb4bcf2498b0e1f84bcb2f38bca28b5bc327982f56efc9e60be4b6f3fe8f312dacb6e2a38b696eeca4624683166edcf363fb8df16ecca3e0c58a7e6ebcdee3fe8f756eac83e217484b21288a96e9ca722658d4228b57c309a82f55edd7c65ed86225f04c6731985816e8d7e65ff843a6015b9f2f484a56e6c2d26e5ce024008ddd6e4cce21d65b8f27a82f9402ce123df90090bfc6ee1b642eb0bf896e0ba5b872999b856e2c56618e5b871c89b830a5832d050c13a0508a2d6dfc23615f5b7b01d8189) (ReplayFast.packedGroup 6 0x20c881a2654b372ce8b36265604326789aa268919180fcb0a14783d980eca7629c876180dc28e0b360331eb891980bcc724204f3f4368d624344e933cf8e913a7cc7246e463b0a385661cc8cc279f8e9e18e602b70c8e61801c242801602737b831d808ce027fd46b31ac828303382c509ec2820098279807c0da7a74fd305a8fd17b2ccca3549eca356601b2cf8411805c02204460132769dfd763c28a26a82462919d662478f2e3d081ca37f9d8e3ba600f37b8319802c07a0615c9b0529c99801c6760b34e9b3a68ddd800ddb63535fff2c48ca17fec7121e65ff728d9dd97fcc1ca7d55fef3548d5a7978d1634a8d267facb322bd8ac17f9dde23535fe32c09fdf2ee8ac12e7cb9e3455fdb1d09de23545fd70339c4d30ecf0238b4c3730e8c362b05fd32c187d97f3c7ae0938fd97f1cd4e3548c161c49fc62255eef1fd8995219c9167bb88657f2ca426ea9eee2455fc73ca8e160cc5fc337a81ca3c79f5f7d78ee97efc1ca0cc5fbb2ae8ca57edcb0e1f45fb304d81857ebc2a60be5fab0c182597e9cc323535fa320f8f557e7c07e1f55f9b27a9f867e5c9920bc5f932c387dd7e3c1a60cc5f8b1fa88897e1c9ea7e0cb963455c632648d15306cc1a7185f7f03f82e97deccca3535f7703f82f92e3cb8e2b04b172c587e16f0c10a6f05f7326482f97dbc29e0be5f677d9891d7dac91a7d9cb6e7d8cf767765f5f254888d7d6c3ba00d5f571cb9ed971bc9c671b5f5302b847d7d3c98a22a5f1f05a9f1d7d2c28e1a382557d1c74a0d35d831eb8a4276089197d0c7367a45f3f01f87d97c0c28a06982ca3799f017cec9920d35dfb2e58d09759dd66247481720588122449df9275c9d62a25f3708e892d7b8c9ca32487c67744ebb7b88eb9218c8627cccf1a37d5f2f02981110cac1a60ca5f2b044802e09c5f273c98e0d7c8c87a0635f1f2928dee0c55d7b75e82c57c6ccda15c8c697c5c1420635f132ea8aca2d88bee3e18f957c3c06a0445f0b00c82717c1c8163cccf322455f0338283297bfc066063802a04442d30a3868e0b45efb1fa888d3d8cb5e3d88f957bdc0721f5500f0ac900d7bcc28a3ba5eef3c68f397bac3a27b9ce2e7b8cf6e2d75edf2c387d932dcc761ae8d1a3ae4cab32d8ab232a5eb30e99c561575e632d1841177bcce23545dbf2be87d9759dd7a0b2488b20f8889754c5ee11b866174eca3e7b5426f774892a09b87d9732c98a3455cb3334841171bca4e2a25c4f1a29ded6f4c06a01c892d6eec2b26ecc0b226557c31f29dd1403c2aa00d50031669c6d3fecc86759432b2978329096c9d20964ff727a9ea53fcca467984fef2999d513faca4676f4d7b1668d793abc4523ab4fdb23d9bb93f4ca5a6ec4fcf1349c4d174c5d27ac4a7f2968a7d3f2caee74e4fbf2b29cb13ebcade7324fa710f9bd13dfc9d25f043332998331223ca5e223491f23d891d245c8f62454eeb29983290cdca660cd4d3b2988d39225ca5e225488b2978889224ca5e2244ecf3ba8ecd3a5ceea3a54f5b3df8f5937ecf7e37e4dd73fa8dd5367cfea3674eb33fa8eb13d8cff63d84f8b3fd8fd93bccff63bc4e1f3fd8e1d3e1cff63eb4f1b3f48f19372cfd23724f4b3fb8f493d4cffa3d44e8f3fe8e8d3d5d0023d54ebf4008ebd3b4ced23f34f6f3b48fa53c0ced23c04dbf3db8dbd368cf6e3684f6b3f2900d3adcfca3ad4ddb3f28dd92a9cff22a94d773fc8d753d9cff23ef4dbb3fc8db92a9cf862a94f633e28aa527fcf6a27f4f5f3d889fd3d6cf6627f4f573d689fd3d4cf5e27f495b3d489593d3cf562564f4b3d38959361cf4a256401b36180197b6c2960cbca660cb5ed726d9dd91f0c9ca29487c17b4c29e0d35ecf27a9e8171ec05e71e484b29b884931ac8fe31a4a8b29a8a8924ec8fa24e492f23e892d24dc8fa24d48ab29b88a9357ca723574d4f29c8d4d355ca723555b8f0a99b8d0d4ca760d4434b29d83490d3ca760d34d5329c8d51356ca723565ddf3359ddd7b2cd2a3498c2e75b9dc2342435729d83557b1c7f22655def0a39d3f26d8a5a0b49dee74f5de70a29de57b0cb923415ebf019810d18fc28e18f5ebb2cd8ba17add7a6621843e6375eb317185d66975eaf3438d1675fcc8675b425b0bc82fa0969e210c1ca760c15c871a2828e75f4f173328d153bdcbee7218ef53c2c7ea6ea880e3c28f157aac2a60bd5ea73328d0e3458c8a75b5ea331b8d0d7a7ddca0b15e9b0d882f17a5c8d60e05e93299828a0cb5e8f29182467735b9b26f80da6e64f0f3fb8f0d7a1c0da1a99e85766c79279282d1384ce1276687917a2de6a1e44dff3ba8dfd7a1ca4609182c67719dcd39fcfea39f500737c8de60b14ec34018ec17a0ccd23455e7f34887327805d2b29d874a74a4f073c78f05246c8f62465e7b05a831d79dc2422918c7275f5e7329a8a8a79bc8ea0e05e6b37b8ed978dca4a78d5d772919d75799c9ea3435e630939d75797ccca3435e5b0938319793c60e7938611363c01a3db8d8d795caf2)) (q (ReplayFast.packedGroup 6 0x2b58b2281e83a152fcb222d8487f12a8e663978e227078fca0e783a200180460168ac62a48ad62ba8ae252c8512124968e55796a221f892674f54b352c9775519c97e3f184aa519523f0e7923e0e85467539858a72d923e70f839d48fcaea53e8ad653c8aee53b8046016946648f94bd72dd4e616283a270fce1e3989c3d5e2c09a65e56c329c8a761d6497f3f1a15612a858a29b8a7653496ba5b0852a59c897e3869bfe7078c465b59cea545813607380b6023997a58e576707e81c55b0d4d23f1a15612a851216296d22b883a238b8fba839958f2e98be92f3e14611f497f25f898226189623f2839e72d96c201696da21f8bce55951cb29c8a76491873647254b352c958e5e2976648fc92683d4fc78558fc684e923d850dc4a0f9613b57aa13a29c8a761d6960a1df931584ec6fe313852965ecb2a0fa523f855961653184aa162997a0aea13a1d995fa48f95e9711cbb2711613b29a8a76850959d48fccfa48f86c165eca6a29da13a567533f1d5960948fc54e3ad8e6940fc78e57e4fc785594c63f195ea142960204f84aa29b8a764cfa17e589903e5778b2a48f950a07181ce074808e65e523f02683ea6ff8e5e70f503f849950a852923e85c903d852d5ea849950a29a847251d81de85c906e2e58d6241c533f57a8512587850a58084aa585933e851962685281d21548e623e18fbd852d6165898b2257a961e2ea8aca29b8a6a57e87821538e663988f9a3e18b622fb87fa21488ed851ca6e29c9c414cfc4aa29b8a7685e95de58595ea695847e48f4fc785594c657a8512587813e12a8a6e29ca14a3f1a126542a182585933e5899c432f4a1454cfca6e29c8a762ea8b22479933e30781a63d99c41860e12654295ea29c847251d81de85c90793f1d5ea577847e85f96262ea8fc585fca6e29c8bd22cc8c3d85ed50a08081c585dcb223074fc729b8a762ca8c1e3f18f662298e5e0fa8552023809a07481be5426173086959d85bc14a6e7616b2ca9979859c21e0e361630bd8389857c6ce5aa615b0b0910d855c3b2490614f8538d15854ca6a4ab614f3438b727705b333269b31852ca724ad5ff72679ff548fca6e29d91ca069923d851cb4630f6143086838d84fc62249b613b086838584dd67214094d184cc132711dc46152612f2d19c5984ac0520e7612729b8a7605280b60736123848971a5ac844a57e5a7f27a8d1516dc5b616f9a7d848e1225b2845257a6123110845e585463733b96c918cc6362558631847c9e227a8119846c14a127611701183a5844cae28439bee2fb610704ba105843c0520e947db70987da01c8489842c82a70961072ec8552711e02a1245a570268b2665ec55271183e93c0ca8e2a68bed369cf0236945a304b8491167c59e65e85ca695459f168859e657610319d863983fc9de0de82f183ec9923538d522d1864e10460ab01981fa82a60f720b8afa01c87dd6ccc9ea09a9dd66cc8935219c9a2219414708c814600d60f324f895283bddda380832d83ad8a669184f66c460e712684a604f85356ccccd20a98d120bd97e701c8afa20b87d95f8c50201e81955f5d7d66989a2e10d97e15f5d7d6107844e5fc57d760384226a757d35f5844a10c84625f457d75f5845610997e55f5db325f560e330c88ed837c02200c82756bbc01e00b82756b5c42610c9a45635d8d66b59aee13298f16b5c4ce13e9895635db566b584d263560db0b7810d835cb0a0f45f672679f65834ccfa63060cf0d7834d808c99e80860cb1bb8ff1831c16a07d43cf2c483cd177cc72177508f05c816642360278098e057d8dbae0c74e9737b9f61177de460938f423a585dd78fcbd21265b3310f9a21696c28e65fc9b678f595b6cc997e69685c6656597f17085be65f5b336cc997a1759a55830c9a619660bf2c283cd82eca4a05c8321728cb4672860b722489f277660b33558d5a3379de182bc07e82ac13606260a72288c51828c082022892d27ece0e3c98e0a29981a61fa8f4a27e888d7c7df1e381609f27082cd6dfc9c6293a0963179b7e8266093774a09224a609b3298b0e24b609724a9dd208da093021827174dc9ca74d608f01d807e24b608b6d988066d760877828d5980fc07a80f608304d81c181fcb762e1898a7f9607b2d8a0773db8e2d7d2c9b67d28de63de9ff530ecc3a1ed60732b59eb13a4de4609386ee1598e9181bcb62038a06b3688fa178fc24228f9e3e78e605f01981893a9e05e3a99f55819ca263555b9709189aa6e55e1b159872e786a05d7cedf3a2a2896a25b9da97ceca1228387467ce8746354606327080d20b4605f0a5a05d3a9dd623a9486729087ae219605f1cb9b896e5c2966e59ed9816c91e3a4ce92176604f813a05e8169abe13b9889817c4ae13684d6624605b12f84c2629604f8139a4661a84ca68c604f81398661389a35815c4ae13784d66b8605312f84c66c4604f12d84b261c604b020a0472c483d97c0c28a6e59e9174fc0861f84b3b0349d3d20cc0d27c0481b) (ReplayFast.packedGroup 6 0xfc84162cf84064c3a1365ac800a40f8982258830e55986065b68d0e33c93554c3c6ca1b396be19096a948fc3f200284168518b4659c84061e6864285743f35ac800a58e843a5b283f231296d50fcd23e545963a02696b2002903e12a8b2a0fc9cea84d930e0c395654c3d63a5ac898226185ee5aa866218893090fcce4e22983f2187862a80e96bd48fc00a29b8a7606781c648f963a5ac84364c3546b02d840148fc41629b8a7648f95160719c5a2cf96ca5ac84664c3d48608195b148fc41648f930e54d8b3e10280ae548845a51a530f117952148fc41629b8a760719c5a2cf923e08195ce11795bd48fd30e48f94a94c3c4621169719419d30e069906551dcbaa2fb533f29c8a761c6871e479523f11784625244d9b10596be5c3842a116845e3669655472c06a045506340f8009415cb3e2b0503f8489062415903e5ac5063848841657a95fa10a845a577876a51d5057105841a1108446591876a524503f107844e105a12258e876a5214d9b10184022cf80ae52a4bcf02b84011dbd7065ae876e10a964d1dbc4165ae9706116845e526973a1dac0ae073cb3e10241bf4ac8d624ab400b490876e1da800a06f815a12a858a0ec85361498bce073903e84a8e2e3db8d9a55095224158c4e54d50572b58b2273f4d9b40fa12a3878e623869bfe1d98d9a724978a5ac963a41584725b2a03a1878ead40fd03e54241cf849814a073847940fd62657a876672481da39988a65e295de567903e415cc4e122503f57e898225884725858d1633e821e41c4d9b36696d5402c1d639bc0920374dbb4028d391dbc76e1da4d9b589954284a9c567244a03026a1691dbc00a1e6476b00296c228090561db96ba1da96b1280c00a06f815a280852614d928a3668a7229d8dba21f875a5714dbb2f18a6a29d8dba0e280fe11e848a2bc8b3e2b0857272e84a52f3cc422f34d9b366928a3668a6a4fd8d9a29c93fe3668d624fe89822589f81366c00a39b8d9a418903d31dcc5a31d50631c78a7229d87161c69201415c00a40fd72e5af4e6f26089865b0865d36eca6a29d838d366ca7229d875d280c3b24a2800a25fc6ea5c1878e5ae450b35a92ad002ca7229d86fe002850a0ec85fa4a2897e1c6871e474497f29b8a7229a898629d89621d681c6571838a08182f5142c50a1bf8a7229d90561bf850a57a903e21fca7229d91da1cd9319002c1be142897e542812a1bf84aa1628a7229d95ea21f923e000800a013955240f8602179854a58b95f23998e5e3168e7e36e856e06b861e1cb933d25fc6fe0ec85fe854928a258898235b8d0e4ac487f21f850a1bf8a6a29d9476859959d21fc50a06f84aa031897e04a81d621f8d9a3688daa39b817628095ea40f8549415c75a5824a0321486fe06f8a6a2618a7628089620f083c614685fe17e82f624a838a1f895d221695c925fc50a1bf8a6a2618a76258950a17e82f60e2950121fc0c614286fe06f815a29c8a6a29d809207580de0ae838a088959e0ec904a4158d6a418450b472897e1bf850a0318a6a2618a76258967252c887e85895b1472c97e16284aa06fa12a38a8da23869bfe014839a1bf850a47296d6557963a569a12654555a729a8a7602481d603782ba0e295b1557c09665e51cb29c8a76472875a5af51cb03191ca85fa146120523f29a8a7607481da0e395013f1c0ae2d1840925fc50a1bf8a6a29d948685995b121fc5e61b496a91dfc62a0f9450b16284aa06fa12a3878e621bf850a74584aa84a8e1e39895a5142c6fe5b041bf12a858a29c8a763f1887e1bf877e48f8522142897e52c81be1d6975552cd6c25af41bf12a852252c8e1e3988e2e3ee8e1a707850a5578bae12481320498ae21548bee0748852062801e01981be51a555f29a8a765c8497f16294b23878e6229a8a76557897e5c8c552074838e56b497f16294b23878e623869c1e5c8897e70e94915c8d72270e952152ccfca0e783a20168ad62ba94b15c8c58a7368a922eb83a23878e6270e9721557d4865b4967225f8ae22eb9ce6545523f12a94d248f8e1e3989d1906fca6e29d812600181be0e781d2743477f1df94d21df8fc612a887e1bf852214296d259c96c25af8bae2b8858a011839e38b8fba38a8da23869c1e29b8a6a124800e2fb88521b496aa17995665ac82c203980de1fe955d1dfc58a3f184aa011839e3878e6221f86fe29c8a76746877e1d695a729a8a7615481d20e395c51dfc58a011839e3878e623869bfe1df8a6e29a8a7607481de0e3950204d81be02380b656983e218a95bd1dfc77e1525d1b12a855229a8a76074838e5305cb702583ed70fca7229a8d665ddcd6e514572f1e2972d5d9c0ae53ec472519c836045497f29b8a765d941cf29b8a7602981cd21fc4aa3f1897e519858a21f94fa5dd54b32b894b15ddc4aa3f1897e519858a21f854e25f8a6a29d87665dd87820e395bd5ddca6a29d838e570476f1db87765c156a32ea9d195a3cbb2124555f07488ed53ec1d215454ef))) (q (q (ReplayFast.packedGroup 6 0x62485f20f9f3221761671f295c9858c7224c25fbf7ef8ed5857ca2e2f2884d73bc92e73b8929844c7aa8445fc3069883e7f0831d855cdfe3ca614b2698c72852486305a88625b4614b09386f675d514f1a1869a1ab914d252c94a85261531eba14b2698a422455ec72098485339cce67b1613b0a99bc144ec1a644e61372f6884d849c9763535cd32719cd1848c7aa39b611308e8e6d841c9c68239f45370cf3624541ef37081ed83ecce235360e33d48e0538ccfa60258e31836c61a2c095e53ced6b628b494b3c98f39222c83e3c78f562528889835caae30184a614b60cf01e8a6d7eecaaa7ee45cb6d385ca699459f1679a5e6cb85a6660607b11e9d02122605302981b9407d106035901d812c82a209848a80cc08a2c560231f587d270980722be8489801cc463534f4b3d28f5d7fbc6a21a393657e5c0820f55f7704d81b97dac23616040f770e80f61225f6770995c97d4c40210180be74b5f472719cd27b78e6d7d0c1521295f3b0ec853576fc82676f5f272c283d57bec96a25b865d79ecaae2af8ca577bc74277b5e232ab8abe3285d8319085850aac65619982aa1605d572c3807e1f85d3f3388d59258c96228b5d233179a55746cbc612655eb2c283d929bcb120f547ef29b87ee57a5ce71fa98b970edc3a1225caf7d0941971fd3a603490913a7ce9e4585c571d0879970fd4d60ec9c3b7d481116f9e0e23145bcb3ba819e22a5b9702b8115695cb1232958cf31c891d62ec83e0698eea7c9888d60bcb762e19de15f8d36e31c93ed5f5c3b211e41831278aae0f6417b05e818200d57d362e891260b57572ab8ab62e8574f25a9f955cec97623f8582198570f6c29b1a24499713ccc71a5c3480b029806604540ef3cc880903ac0ea00080ed5cbc2a67dd5723186860a31785855c6ca4280c570f1c5871e48054ef11294ed5b6c4f684456d710c9a555b4ca4a79e56cb0a3a0055b0c9a276045a312d85a15afc06a83656b31bf87995aaca367d945b717185b559cc4ae81442d327082d1595ca3e0c649272c38925591c29e833563b02fa0f958bc13e5f856272769e5d587c2ae7d14faf0158fad585c99e28d9f6939bc9c639b560b0db9f3957ec60681255f36f288de02e4cdf0de9c6d335ccde3359de276d8d5557ac8fa72b4f7f0a9810a3df55e7186860a3178ca1577c35a0a782fa0c19e21574c83e7be55cf6d198c22169b3d572c9c62939dd1571c6fe1e955c33329a7d56fd95a662859265955b35f497d556bcb9612155a7839852955ccce255c559f62898ce12e988d561ca367d89ff555cc2a626555670a79dad554c6ee0c6554374e9bae78e5537808832d530c6f653055030ab866553cc74275754d70ec84892e7c9e22e754c30938a467554feb27a9e5d39bca4e24b492724987dd2e3cb7e2e34d9b26a8fe9261c9da3329fed260c14a6f9497f0778e6d063c01e00a818d12fc07e2c19c7d128c00a25f92d6260898636696ba57a84be13c967212896d1366c00a25f92d62608986366960212c84e657984a25874d9b002897e4b5898226184d612b95021289681260d536530898253c94d5260c606260896236654c3002897e4b595b257094c212c84e656b84a25745537002897e4b595360f4807a020806e53594c356c95c213894c154dc9822588b1236641bf06f92b5548cbde2b0551702b810d540d7425ae84de58054e701ea0d5534c13e12554c72bf807a0f4549f731a129521c47a48b533f2cf8405261c98653494e613594c5261c98657a84e2580498713684ee5ae497f4cf897e52195021d9898229a898629d89620e294f2527550b1808d0d540ca728548d6a4ad549f52782f5521c97e1d98a6a29d94860e2903e002898625885fa52c82f5521c7662608962345948553cca6a29d838e03f838952ccafe52c54d729a898629d896285854b311d94ab01b83d118dc47218d549b5268e29527c602366549b36880dd524c4b6841533f56c878e56f523f1a29b953f3cb3e1034d9b343948521fcade3f346372cf80ae10343f32eb8491002ca7629c83f21bf875a00293164cf8982261903e36685e219743f30fca03a00283f218d8d990fcc87e0fc879a29a8a761c49352478906345190577a4876f3809d390fcd062260898625883f219885f21db4f3f3cf90d50fcd06226089620fc86061dbcd0e48f43f300283f21db9062105898625882f602b840a2cf8b46415851e3145057415845e53c830e561505755c830e535487f52490620f183f20028a7229d875a1058982261865e21f85725c3845e116974e5279d22415549326089865b086650fcc3f25b083f221f96bd521ca7229a948670f945635a9449521ca7229a93fe4fd8d624fe487f4cf887d4c3cb46101523f29c8a6a3efd35e4d48c77358935518dca7229d935e478873a4c243f35ae800a10584aa16283f240f96b248f96d652496ca119948602b84024c3967284d85065b48fbe2b28fb23f7830e55985ee18196aa5b6863631d5493002903e) (ReplayFast.packedGroup 6 0x26e81a60cdc9fa0cd61874898c724874c377788c3555cca7255c5bb30a89bb1815e0566675a331349a31815d9ba130984180bd0d680b90cd5f8d7e24fe5f0787f9349079c16a78d81e608ea1e57b6ccd27e14f473349d4527bc28e5b282421bd8dde3788f4637b89ee0c64f4f37f8f4d6dbdb8e0a99dae01a8cd22778a6a23a96c67e188de281a1f968de24e78f8d4d59cda3681596726af5a376919a7612e9a35174c73e16145cf33e9b6d172c5ce17485c96dbccf26db5e5b1eb9f0576ada7e2bd8fe9357c9463578de93d5ca467964f5327a8cca0a78a760d89e2e2818a0e28489967de80ba0d24f2b31282252d9c0422b3880624487ba87c8b653c8ccd21974ecf7679b8e01a827d385caaa2cf8cb234443531d1835e0a7964676a8351299c27e0bd49ff8618c790d3cf2a38583350b3c53217e852d051c362277814688e40c30308409089dd6e3499f79051c1460d341ab0a3868e0b341631c6883e2928a663d589fe3d48dea3858ece3c8831e7738b8a76186de7e2804e058822606a9cea3638e55384c66e3849ed98b7c97a25782f58b6dbd27b762d72939bd27d162d32bc8d098b3e2463dc5c9f1538e662299789548dc9e736518f3328d5942bcb3e716505323f8a1a28795213becae63be501f407905203680ce42b501f407918d8b2cafa1f762c720987d13bec9127308efa32049e70a989e63394d93364840e02f89958b0d3564d48d6e4c562bf00a802204561f787d91c1663e2be016806266362bf658805e69b62bb08a82518adcc5a15b45d72ba85d601683a906cc13273a81b236f8e558accad60ea627f188a27d8abc41e0ea4e433908e5a8aac3ea00384918a9ca2a0d560371a0a0358a8cc327829fe50ddc37678b5ed728e9ed58a7c0a682055df0a783030be95de08283020d2629b0de9e2d75edd7a5c6485f2929cd2572823a1ea885e0c4629714594c5211c84622a629300b8032070423308c83098a3c3721e8628b29294258a1c9b228fa2833a59655040c3720406257122847e02b8411657e256657627f6ff8e7672d8a9e15b4da72b4880603a8da61ed43cb7c985320f25dab76a896a051c2fa0bc80a601a814589ec06e89dcafe0f56273052849589bc90223e827d89acd624e662675c58cf25df4c5f31785797e5c6067e56263024803e07580e13bccad23e987b63bc8e35897c14a129609b07897c9791de460938f4237f83114a3c0a6044895300881c113cc4f24a348132518952204493327489311dfc42a1df5dd72748a528269dd5127c02a102418317884fe127858200c8181896c85a83ac12a05d5a4302b846a04659ab6909a6210c9a25657d99e668845e66a45af65785ae69944f313ca0ea13584da63860eb13c98b613ba0e913cc4f213d84de629528f896928e61a84fa83a528f139928d896da5261e84e269d6257895844a1109a05895d9ee11499e1894dd2e7bb624f2f58499892c2423fb62472978a3a7e8624323e88fe32c623f33884a62f58d4d88ec29e0d88351127c02600884fe1278abe160623700f8aca216a23320187b5173d98266285ce65741b706d8302577622f3329f8587bcbda12761eb0919f015cbc3725cb5b1b6c686110acc2b21975bcb0918fed2e2c71a0cc498f0a1898e6f24b7b2e28b7a77860b74fb8d6a5115f8f3c781ca87b493f383a0b63c9893e2255f4306981ca3c79f8e1c48d5a305a1e95f0cc9227397c15c6c9a25c6480b07e880972fcbda7d05cbb1909cba72f84a5205c9be205500301590017c1c9a27c15fcf2689fcd7f6cce27f65d6726a9d657d3df4e356622b21b8c51210c8422f761a33178cb1732c9667324893069a1a222462272e08d11888cb92342621f4f58d6a506621b1a586764e862174fe8d6a51562132c48cb14a3c4ea61c505341480d24a3620f24088fe15f620b2e38489881c9ce7755c4f0369c4d880cb823425f8f0729f8d633c9b263361ff31c92f97ffc2de1215b1b7ff86096badb766ba84ba6c661fb6ee8115633ca3663347cf1f3892d87dcd6247161f33bc8f9587bc1a687ac32a2548895879c0c67aa61e30728f1e7d761df28e9dd9876cce21d08d597d7c83e0699f5d82dce0e0728f263dca0b5777ddde76d5f7325a9f71247c2462475e770a286a279d61d71bca18124ec92a24e89ca7094cd73358d51874cb061f861cf0118ae20ea61cb020827d871c0c620449270218925870c4f667c5d531219d5211e61bf3b48e4186ec23a7735edf24b9ede24a4fc33e18fc186dc4d653b61b310b955d357c1ca7614c3730d8d5d86bc6fa860480f1fa880d86acb062c09dd1869c07609d61a33ca8e163ba619f7719e51866c7421e85abb2f8959e13484ea6ae6197029803579ade6a0c761930a2829645b618f4cb932605a87ae3f6618b43390b21eb90c17e7c8727e761872a98fd5860ca4a05c831d85fd33a069907507bc1ee0cc5c0705d9c062fb617b32787ca24e4c6b3238c6985cc1660c7616b02d81b9252c7ae2529f897cce08e)) (q (ReplayFast.packedGroup 6 0x28f86e234888d63dd831a29f8dea3af86da4d3860288893254d3d2fa361c5664c248d728fa00d0c0d35a762934d06dc7464d783024d48a6206d83661cf88c271b88e2235930a4ce934a4c9932e0a38cc223d89aa29087ea1eb8d862dba30106dc1b6451430306d91460c099b21d199e34bea1024d759b30c081b60d9873e1d195de1b886fe45193426788c6e3429dfa2e492424cf99b24c959e3366934a3269a0a77e868a49059b31a299b203699e210697c652c99a1577c3661e943031cf930906dc1b60c0830731d87464d743030c0935106dc1b60d9830627a95dd0c1c73e4c293564be8e920c1534331d935d0c1c3061d193424d39faa27a8d624d15fab0d995dd4d0c3660a79fa90c1c3660a783060c0825a4d043030d9829e2778301806c47a80684897e2cf267e2636b05a88658d9c41e6bf5f1728b886a7c5636315882fd8c7ccd276b493709a89357e0c26a8815daf2769f81769c1926145c63769829e0d29dae0be80a68c791c94a3c11e4a38b9671883490cdc1a60cd635f3269dbf76f8d09878e1e278d635b3349f8177dc9be77d63571d29d3d1f5c7d67bd82e98d4ca467906027292816a8099b858d3d9ee1e199c98d2c34207163472768cca3ca8d158d0d63a894dc6a89440ef26887ae1fa80ed8cfccca7de8c4a3455dbf73495ca02188d276f633b09396a98cdd656753832d8ccdbae5b44ec33308d2279f8ec234e632f11c87698cac2a673786618c9c2a674782f98c8ccce2dc8d158c7df8677e8b9633395fa8954b3b1a28b390b2ddc60b257db5ff97ea10697d989fc73e1e65a5b19d9a5988cc3661e85f2b01a9f2987ac736892619b0dc87a53a4cc7219e8e917f0dbee3f25fbf09196a97abccca2739ead1dbc76e7d55e7b1a0828e7a39dc60955ba70ce9ba579bc04a88c5e5b1d09d3e30b9fd976ec9ce3455d632368c11730da9e1129a89705ceea3dc9c132519dd96f2c37286659fb332822669f59f726580ba0d559f31eb8f091f5c0861f559ef26aa1e967add627d559df1bb8659676c0d6675ca4279659d30339e9d4b3c2424b359cf7ef8791672ca466f259c32929fc14b3c2464b359bf1c59db966eddc680d599b79b9c6d26ec9ba27e49432509e1d27bc9be1fa89ed652c09220180e281a8b69617c59a8ad585721c9dbd611ccfa2da583f2c9843a705582b0098581466cd7a46687bd5efc05e73057bb08aa27d3f5dbfe3f5579300a818557ac61e161519b21481912d9cb267044b17244805635e8fad2afc0727f449cb05c816640643cf216891246643bb05983cd022e31a0ee8b163e289ca01b808a12d97ba07889ff05c90c10f3c17242f408b8c683ba3e28b16272806e022803a6748b0a12a98525e489fe61885fe0f38c121058abe79e8cb233a8b96241a31e61549ff8c683ba3e28b16272806e5e4808a61484aa6748b0a71d982a31b89fe82f84163118c4e61798562c88cee2d94f8b3e2983e12b98393e2c4da12d99992c5cb1613884b66714b1761384b260f49cb12a99d22c283d210595ea162a31a8c585e23e2984a618984631689fe7098b161fe89062e698562b38cf62728b6927fd86217898463168b0a12a9c766128c1261898522b9982a2448bba6178ba61628c4e6158cf22c889fd3e2d9d212a95ea2c29c768c583d20ee84b6676994a5ef8bba6758f8a241891267c57bf12a8b0a3044f8b0ee84b667085e266f99d22c284aa71d994a676858a316804e3e29c266728ae65ef4f8b10587fa2e699ce2b38b2233d89ca2d843bb8c699d212a99ba61084ca13099e66678b0a71d994e0138c122ee99f68c899fa0ee9c266fd808a2c587fa2e6841657a890667b858a1788ace2c899de6788b623168cf6272cf963e28c790eec4aa13299e6130999e2c29c76653804e304a32267e8ab667a89120ee816643343bb67e99ea2b984c266784ca67984aa2c29c766538912013893627289ce0ee95ea17899de67897bf35e817271e43bb2b98b0a71d994e244806e5ef870a17883ba67799e22e88d7a67b880673063232af85fe0f3a31679e8cb2105808a01b8cea2e5890667a97be67ba31f2b488061eea1f387c8b698c6c4aa06463133e68e4d674c4aa67481928c4631717fa04567ccb1667259d367484ea13499b9674d9d212d99f18c4d84261684ba60f5e4b79287918c3d61e28a9d298c2cce219943370a58cc21ce83358c1c7ea22556375ab96a618896358c0c24624662ff3c79f89247ca462476067090900740183117d3e0667d362fb05a8a4e27196d237c8de60b2823a8b5a1065e96207326a2058bdc02a062431729182460c562f3292816a6ea62ef072832d06dc9ea06d62eb32689317f0c16a7f061e38788de98b9c4ea60660af21ca0ad051c29e0515f972c49f9588ccad288c62e3005800e188856e2a783ed8aacb2a2eca2a9736dbfe7079bd62a69cd9704dc120fa61a333489ea7b38d0e2bda1a16efc10a6ef623b1a982460369d7987fc1d60b261fb86191f1879ccbe0a5872e) (ReplayFast.packedGroup 6 0x18a841e0f986c659f968618a841e2a79cce59d856e00483e1733cb265a49686733969a18a897625e83de199841e23f890215f85e617a955a5a78c42175969638a8efe0f888fa0268096544947e83d9cc25a294ca2169c791b1d68625d897a0f7866623f890216186c659d5cc3019890204da1956b4c8fa2409abb0b7827568fc8fa240a1a561ed5760b09495526d5620b09481258c95e2584423108804616f82c2526a2ad619e1be30844d312c98e1133d866134988a13398a5134c4fa1349abd619d8b66b184ca6c4559f6ae959e12d9ad112bc4ae13684ea12d9a3d12bd86661e84ae627586712e84de6195aeb32a9cc26ba84e21399901730e02e15097e1721c4da13a961971adc267e59dd1423cb0289045b733a908e16d8d624fd5c632689e111d7c5b64fe45cb1d78d1516dd08e35a8d6651245b317285b216d99621709995659c02e00c81b916ecaf632b45b317285b616c85ba6595c171d3a0fa1d65b936e4874d5ffcfca5ff9b5d6fbc85a30e5ba32ec9ba11d7ccd2332875d6e8d55e70d849162bc23609d57d35f498ad3e2cf8a8155b2704d820222880b60704efb0178ef93bcc04a3bc4da70128da530ec06230e500b00f900906ac9c206a40ef29080ed20cc9be20c4ec31cc8ec16c0ca3a7f55aff0a9a3096b0c9aa8c05a9f271a2d568dcce268d5a933329da95cec9025ce413312e81316a2c20282b491f26a891d5efcae65ef5a4301b9a416a0ca3e8a254e714794e5054c15284d5a67054a1ed5f0ca525f05a637168ab6846488b297888903dc01e03d5a4f812a0215cec97a5ce5a4b293a10568edd4e5b45a2f80e841202f9c69689ccce2cf9a7d2dfcaaa2ae8cce2df9a2376e8cb1682ca3e83b59e31bea17166cc0667ec4cb72b68cf232d44f313c99ab14d92c560ec06604f8216061580f0b080e530ecaee30e8fc9601c75202287615ffcae20e9413304c83f15fcc4de13a98391f3ca521f357eb5ff97ea6e8845e11697f15fad7fe5fa9a8a1189a9d5ffd8065ff842e10c980d5ffd8065ff843e6bf580710a843a10d9805109d9b210999aa10a843a69359b366c9cc211084526a459b36899a221179a2d109c41a109a36527dc6224d9425b09f80360a88259250c6ee159872e0a586768929f0227d89413e0c4b66b34dbb774860624b473b1ce8cc236e9b81373cf8237381e9656c7120cb58ff091a03524fca3e069893e7e39c1563ec37e71b58d328f9e41625c74659157db1ab80d27a748632928861572ce6e57e95c95edc74a74a82ae8a957773dc8f1e8c156c328f9d3a05986f27d845af6eb9d3916ac74688c45a7169995a16685aa16b55bf0d995b302287a14bad2ea6929a3a12d9875550c9ea3349d9e8c9a32a77f544f37b8f767fd535b37ba1ad4d3ddca794493732689354cdc6fe7ce49372748935169d95a56f85961699a654c8c47689e53070de87a54c0df1e0cb4a172878a1626552f32ea8ae22fa9bee84552eb4ba84da1309ac14bad8aa12b98954a3cbc6846523b1bca17148cc6fe4b1513328f9541423d08e885944d43ce19e0c4508f5dd93fd3f9dafe33c9b253f6c17205990c53c1c21a0644b3b2ce8cee33c9afe69884da6324b3b2ce8f0633e9a6613698d13c1da8213698fd2cedb2629dccfa6c049933018fe5254cdb236f817600081ad235c79a1e98206223c342814480f2eb85a11b6db7a149430309f801e25441b7029a2be070408b022836e71b88d223781b60c0829e8a6a0fe27787d622f8a1208e82fa0d280c601aa0aa029819e8a481c209f814a1e995c618085fa4b19c624cb81721b698a261b84ae62346db1b6934a4c987ae5b08cf663e46db4c893464cd853f26887ea1eb883e2038f06223430306d9076022836e71b88d22378302451853e4c8932a4d185d326f87ae05a82463f6453f270934a091a18d0c0c08a0db9c6e23488de06d873e1d18a7633a96c62768a0628488be4a386da31b88d67d483061748b561e986e2264830257185fe17a92c60648b3a5f6853e1a2908e5e7430343c830226a99d63fc92e90c0d3060c0a1024bc50f34cc930284092ed264d13244d99d644f45d3022836e23781b65b18a1227688be4a388d60c18a061cf8a767d486da71b8d162648cc60d2a2921748b3a1e995b217fa2112ced7b648c48d7276a3220db96c6284873e76b8b96121899210480b60d246db06d808a0db96c628488de27688be4a38a061cf8a7677e9e063439f520d28cc68a485d21b683070c190f203492391b6d7b64c2430703380d644c408b4d4808a1d193420d791461cf930a06d87461b690764d78a3e84092fa32683051b6c1b641d874628f828e26d935e84092fa4d282460c18c6e75d9c8675986f249080c64b18b9653543070a39dfa34292422e48b39022c08a0c19351022d3521e981b61cf87461b695661c488d628f86e21bf92c641d935e0598d220c78dea37b8ebe3dd86de29f848e4c988ce0224b3b2ce9325235d30a67891451b6c7464d787121cf823a)))) (q (q (q (ReplayFast.packedGroup 6 0x6882bf1fe88067e79689068c04600e84420e78e2a368800258c94ee039969a84b9511021c4de068969500dd47e011844200e800258c839e38a8efe3688086039951224080b604d803601d955a2cf81a25a58ae26a29b265a290521ee8af6244969d039c09207780e1021d47e011803a110839e38a8da20009632021955a68f82ba06896964bc969a6c9897e544408751f84420009632039897a257823a0b082f601f968a02181de5449b265a681a24bc9695068c52221e8f05021c21a23e90ce40487ae1bf901a2348395005d66e11080e600e800258c88fa5328052136839e3868e2a39d8db236881a2108947e07885c21fe80165a28afa8b287d2021885255681760b0800e0374017014803a0e78e2a3688efe36c8e263768e1a39d80e600582c2037800e00481761eb8251005c6e251688f25568602179969e59d80163eb8c4e5a540171ff880224287ae05d800e00580de8ad831a0af86263d345c3078a26203a80e254482c2004955a18085e65a796768ad861e74044232cf966e53284da0e688fe11c922e264852d068d4ca014803a59b8442136839e3898eb65a481a208f43ab01c88fa7e49ef61f7969e2148b0633d96963c08b5d068d69259b8442039839a23e890225c897625782ba068947e12282c2556860209d969e344808633d968a20e88064a441a30ae800258c8a22286890202b81a20ea968a01c8036055820620a9f2d0eacad6532805200e8442136839e38a8efe23e87be087816a43341a313b824655640e700e800258c88fa25d895e108955a039947e0ea966e11085c25a481a25a78d1233d82464e341a3108955a01683aa56a966e110803a0e6800258c80e651f85c25a4a2b238a8efe2b581a20ae80ae23e8902423969613785d6019821200d9c3a4b387fa05f824675587ba5a245d74238591170c8fa11c824649443ab039947e108955a016803a000963223f88fa59b8442170847283d8636494968a1878aee24483aa5a78e262bd8eb61af8cad170c42259b8442556805a00e96928ac8e263ad966e16fd69208fccfa1e386c1068c422556805a59b844200e96928ac8e1a0009632039947e02b839a23e890249485ba4239696137922e14b817a0199cc24108036045951204988ba08f81a249345bb5a48976257969e3448cf649541a30688d75039c422556803a000963223f88fa25e895e031844e0b082f643d915a039969e175891238a968a36885ba2cf8afa59b807e2b085be53281e213680ea44587fa2ffa02116fd66e0e69696137852e445407f01f985516ed69e25d895e5a48d1233d915d039c03a257842225e80c60bd955a0b0844e43d805a00096320e6908e5a5a1ce38a8da216f94ca16e951202480e603745bb0318a1e2869b262f788fe23e848a88285b916fd08e5a5839a05684f6164c52e4b1442323e890218a827e021859242384225a745935a2803a532839a2868a065a5888213d885a14b92c9108c03a23e827a0ae897a257890209f806a0be947e11380865a28aee18a94ca01483aa3898eb61648e2a3688db2108870d164c76633c86c1108d00a54488fa12a966e07880de03a800e05d87ae2a3403b16285be1708592556969e59d803a5a4845218a94ca2409caa17d968a108947d18ac07689b4423423969600e969220184f66fb403b2bda241000c3de000858a5ce9ccd000c41e23e803a38a8da20008aee2b88aea2b5968a5a5969e5a484be83d94ca51f8052025862a03880de1fe82c22499559000c002188967623f861e2408585039c1de59b400300094ca00e8e1a6ff841e039947e02583e1039c3e20269cc25444003107800200e8e1a6ff8e7638a80e65a28062108980e3f85abb0c3955917dc8fa240806a17d827d603c8fa240830e556806a5a1c276521c2de56a4fe359f8fe256a46bf33a86bd3f8cefe1e584ee55694863f8969e71e816a2d854870f7897625e866259da2e208a8d8e0269cd65444fe323f890217a85812d8c8fa244821e43344ef23e890201a9ab9108c03a039968a0188e2a3688e263f8841e0f788fa51f809618a8422037955a0ae84ee09e8602179969e59d8c5a71944ef056839a59f84ee14994852a3c20e43340e738a8da203994ca2a38e2e3db841e23e8b6251fa0f620a96927e48b26749969d2d8c05210788fa240809618a8422037955a0ae82752a3c072021947e5568096108862b078966d039ce2e3db8e2a368841e23e807e18a969283da2ca51f87fa0118096039980e0ae86c768f955918ac8fa01f8b262d88b5e1fe8cf67e4969d00ec03a10788fa1b1400310783de23e897625e8666733800238d8e1e18a86c72bb8ae25a2969612f94ca84a84da59b462b0008e36387897625e83de1999cce00ee2ae00e8046016947e55683ef6b495a9000c97625e83de1999cce5a1862a10788fa1b18e7638680026f183ee5a48a8e8ab8062011968a759e0f651f400310788fa00080968aba2b251f8aee5a4a0f65a25ccf162859288396751b1d686) (ReplayFast.packedGroup 6 0x5ec002578804201b8086145a3165a7805a5a288fa17e955a2448216433405b00095e201088fa163404359e947e0218002578897a257827e55682f60b080425a4817a0af94ca01e8516135805a8c59152171969d0afc00257888fa0af83c380c88ce70842bf59b947e078817a010969200095e2021827e55682c2257897a0bd845a25c968a20e8da6201885a4549696171908e5a7417b010969251f8002578808609f955a0b0895e25e82f659b845a23e897617f969e3448cf646d910a24483b25a2912680c9c2213594ca21b84ea5a5404351f8002578808609f955a0b0895e25e82f659b845a23e8042532817a11b91060af85fe5a789125a283ab2099c210afd4ca02180025788a1a2819df238e851a5a288825a5885a43f427f23e890202085fa09f417b58c809600f966e078845a0b080de365817a09d967616597b909dc8fe240858105ed66e116808600095e216285e25ee9675010c0025788afe51f966e116808625d897a257807a145a2960f69c7611b858a178955a0bd9632198967601082c25ee80961888d963aa911a03785421ad408759b8002578967e0af858a09d808618185ee5a7967659e8c5a1e0842214783b20f196960ea817a51f852211696922cf90524c3861e32d417b09d8002578808601e83ed021c3c209d82be59f966e00095e212f9696139967a1e092d60ec966e240928a117842a116969258c947e02b9cc205e951202190a916dc85280c452351f966e00095e22d5846201684d64a544bf09d800257894e60f082be59f966e25d897a59e878212f85f259d852211a963219886224e8452355683c259f966e59e878225e895e51f82f60b0918912fd67e59b967a1e0827623e84be5a2800257894e614783c2556897a257969e14889122b9917e0bd841609d82be16280025789cc252c846a544969258c8cf60688fd632043c3556800257882be0f085f25a7876659e852216d968a24488fa4d245b700095e20af85f25a78276162967e59b88fe23e890280c84be21496961398ada2fd8fb23ac858618786b6117845a7599691148d67a00095e223e82c251f85225a2858f20a9c21148d5aa09d82c251f82120ae969e00095e201e82be59f966e23e8912148969613992c60ec810e4aa80ae10a9631148c00257882760b0947e56a82120ae82be162851e21e94b27bf96921fe8cf63be43c30f0800257882be0ec842359f86f24b143c3556967a0af966e23f88fa25d897a2579b1a34583aa8cb947e0bd845a85643ab59d967a59b897625e9632198842a84f427700095e209d806e23e89025a1842109dd66e59f94ca13882be00095e209d83a30ec92c509dd4ca51f966e07883a21d9967e13882be00095e223e890225d895e14885320f0967a1168422181969e0ea96923448cf656a905a0dc82750ead66e116966e31083aa5a69632723a1b10eac8fe0ea452359b922e11696790e8d66e59f94ca13882be00095e20e883c24b5878259e43a323e89020e88276108d67e6ae94c90e8d67e53283a26ae43ab2cf89910e8d4ca521800257882be59b967e138967a1e092d60ec947e11692890afc8fe24085820af83a20ea94c90e8d67659f8002578897625e807a108967a198858e148846e89d42bf23f8902160967659f82be23f890216096760ea94ca59e842251f8002578807a59b845a16da2760e845b71088002578852211b89f658c452351f800257896920169376135c8fa25c895e20e887280c442359b967e00095e280f9696139807a4c896920af967a1e0845e108846a58c8b26188a141108d66e5a4845e00095e229b85b90ead67e00095e26ae88fa240a1c90e8d692031800257889722578e3a5a2883a20192490afc58e59e41a32c99bd501cc07287440632cc81a1016c8fa0af403b244885a4b6403716d875d005c8063bc400359e800258c803a005967e59b8782135844200d805a3898e1e3ad8e620188549068c8fe2bc9fdd018d66e021951202d967e1e08061021c1d207681de532947e0199765018cb3e102841211c861e51f86b607882ba0b086c6532405b59b8442005967e135803a0e783a20168ae25a5403759b801659f84d60e6803614a92c500dc03656a405b23e8062014968a12f94c900dc03651f966e110803a005967e13596922b583a238b8f6e3ee805a20a83a9016c03651f966e005967e13596920e6968a01685264b1405b000963202b966e110803a005967e1358ad60e88e263ad80660849ad2556805a1fe81120ae823d016d66e110803a005967e1358ad60e88e2a3bf800258c88fe86d97be5a6969e2d19fe100dd69259b8442005967e135839a23e80c6122922e068852620184be5a2401756a966e0058036084805a12a84de064887a5a5405b13b955a0168212000963201980ae110803a0e78e2e3db808610894fa5a444231109845021c4ee556805a00e84420e78e263ad800258c80ae01982121fe811604484720ae85bd00dc01659b839a23e947e02180365a4848a)) (q (ReplayFast.packedGroup 6 0x150c52218884b6123815a162854217f85324ae454318895965e1822a2038e4e39f88a615b8a9e1354523188856212d858a23f8b0a14885422ee8ac22c784d638d8e7a70c85a22a8856e08a957617f9595150d74617f978d148cc6e184851a148806252c95928b794b60b09119148cc6e25d895e34492d233da2650fbc4b6032964a0fb84b62b6812e0fc8e5a3ee8bae23e8521020c1ae12d812e23e8bb25a38e4e39688a63ee808214580ca592827e5988ada148c87e2fb85b6596451710a862213bcb2a0f944d710a86220f942770f18c16123897225d8b52148851a414408304b84b65a38e56305827613b83c61458b3e14885fe146808204b84b65a38e5a3ee8e563938bb223e84d65df977280c8ada742408304b84b65a39c1e3978081148c12e12d968e7078e5e5cd80831e38081145c12e12390521469576013822a363808e10244ef09d812e12d968e3958e4e2ec848e48b9bf6117845a13594b252594a217f805a52e44d704b858a56097365d7804e08a85fe13b977d06bc4b604b858a06b95f61358bb25a38e4e3958e5a3ee956e5c0804e08a85fe5ca83a223e84ee5c4a0326fd8852146971e2b68bed13bcc5a39f8ae63638f8e2c79c19135c4b604b858a55b97025c9804e08a85fe2d1972a0e8840a101808e187a2b612fcd8e3a144232ec968e2c88e5a3b48c1d103ca1e84941af57d86d215884b604b897625e970219896425c281ae0fc827e5c741af5c0812e3958dbe56e87961d383260d0951e076809a06b41572888a1a2408b46728840e0559f590fbc27e59843cf23f8b461028ac20ef86162c096190b3c45e33d8b5d0afc052110839d032d64a59a85fe5764083117854d016cafe000805a010808211b83b20329c7617b83ce5ad40cb5ab88fa25d897a25782f60b3956252685e224496361989169020c042016800204b8afe0af84aa0f48082257897a0bd8ae6015858a23e94825ab82ce55882c2178891244196a608a8d7a8ae97be37480ca35d42bf010805a0008afe0af83ee0f48082257897a0bd88fa5ab95625269bf10fbc51a5ad82ce17b83cf1b396a50b3d6b60c395610afc05a010815a28187aa286888223e897a25782be0bd95625ab96ce52683cd0afc05a01082be05682cd0afcafe25e895e0f480820bd803a558805f0568a061ea8a1a22088fa24491224b682c2216971d00ec15a28187aa286888223e94ae00e946d010c05a1ea815a2bf800228688fa28184b601788820af83ee52b885a01083d24b68082244946d010d4ae216815a015800204b85320b385e251b804252243ef056800212d8ae623e897a25781e20fb85320b385e20bd842211684be56289120b0910512fc4b6015812e2168bae7014423015812e5c7956e5b7885a010c91201043ef0568a061ea8a1a22088fa0f4922e020845a55b803a5c742bf00082770ec808712d92c5017c00212d83a2018800212d805a2b9812e2bf88fe09d808655b972602085ee2ec968e0f4805e5b74087016800212d806209d82be04b83ee10881e202185ee55d95921e09c45021c05a018800209d84b60af83ee10881e248b812e12f878202144bf71197461b396f5108c00251b949617b86ce52243ef2bf88fe116842a51b947a0208b3e26483d10afc5fa146956e51b845a48b427712d891209d827f14692c509dc23a0c3895e25e82f623e9702525987a1169105016cc4e016417b07481da04580a653f408701884aa2b988fe55d974617b8bb25b88492017cc5a3938f8e2c78991016c05a52c815a14c405b11d94b21ea815a28688fa28185fa178851a220805a01796de5bc956a58f96a6216891210a9299017c97625e805a198815a28187aa286888211d805e244956e558958a216955610a8622499405f52c84aa015800204b805e010887e562405f11d88fa25d897a21696ce5c7805a198966210a862249a405b11d8769010cae671e8eee35e9c1e0fc971d000c8fa00095e2021804201694b24c8a0f6145851a17f85fa178968a53296965a7967a55696762b98b15016c0025788086010827e5a7817a016968a017827617e955a2d895a9017c002578808609f969e5a4967a33d966e117895e25d8d1201794ca016968a2868a062c2969622084ea216929e0ed92dd09dc0025788086010827e5a7969259e8cf62578976344805e532805a5a2806e2868a060f6851a5a5888209d885a59d859a4de427f23f88fa25d895e2c485fe0af417b00095e223f88fa25d895e05e827e5a78b120afcd1632b427f016968a01095aa13b955a2448c6e05e969223e8976257967a344827d05ec042021966e01794ca56a84ee556805a5a280565a48ad200095e223e897625785fe178969e59e8d1259d89121178cf635e92a671e83b205b92e5017d692016968a2b48002578804201b8086145a3165a782be17e85e205e967a5569676074891201791990afc002578804201b8086145a3165a7805a5a2969223e8976257862a556967a344891209fc5c633d938d) (ReplayFast.packedGroup 6 0x16c01278f8001006c8fe7fa4013056801a004848e03a8085006c01a016801106bc47e109922d016c5e212d848e01640eb3118531020c052013954d018c45e57d40431e39eb1006c01a55a801201084b6123815a3118061010c48e04b84b6010805b0568c46164404323e897625785fe5b796fa01096ea016891234496ee1178cf64a983b24b9404301388fa80c9c2221487fa010817636b8f9a3678082522845a0b080e9020c7fa23ea0f65bb845e71c4043078882a522401300684b604b858a23e897a02082ce01086e217885fe5bd956a58f96de5be8bb25a3804e2ca842a3939ba254888a6375948a546877e65e96e600495b61e582060d083820ae825224496ea708a0f66f0827648b4043020801a12d812e01096f65b8963e5a39c1e39796de1e0842a15340430b38082010827e02082ce01081ae0c3959106bc0820b3804206b83e70c3955506bc4b604b968e39388a623f89022ca842a06b404317c84b604b848e23e964a5d1974a5c0842a0fb9ba25cd9496010a0f65cc43cf5ca89125c442cf020801a16282ce12d812e5bd963e57b968e106949d0b3c4b604b858a23f89020b3962257d95da5a3842a2ca8e4e22981ad0b3c4b601482ce38682be0f3839d0b3c4b604b88fe2409bfe707968e5c9966611085a22a681af57a83e5020c01a12d812e162808206b957655a959255b85e25a384be55341af00680820b384b604b858a06b849214885ea5e3972a1469629148c4b604b97465c095fe146d68e12fdcc60af449317c85e25d241af00680820b3848e23f88fa12f81ae17897362cf846e2bf80424148ac25cca0322ff9bf506bc01a02084be01384b604b858a124968e3938e2214681ae57d451b12d848e056858a0af96122cf92c614b88fe26492c5135c8fe2409d81124c4b604b88fe5c996225de82be2cf8e1a70784922e98bae2b08af25e044bf01382ce12d812e16283ee17884be5c9962211782be3868e2e7078f6e7498a9a12444bf2b3968e3938e223e683ae0f895f50fbcace5d197025a3a3120f842cf12d812e123858a5bd96e25a38e4e3888f9a5b782be57b85fe5be83ee5bb8b222b382cd0fbc5fe5be8b3e11b8afe01090525ba851a6fd43e32c882cd09fc30e55b41af2ba83ad020c30e00688fe240956a16186421b29579006c6ce006406314c92c5006c062006839a15884b604b848e056858a55b86160af8e1a6ff9c1e5a3959216381ae5554063006805212d812e162822a01880825a38e4e3958e2239f839e0eb8416112841a2a5856e363861e02396423f39715020c06200680821b4856225d897a09f97025c295ba54786620fb427f09f83cf106964109fc4b61629ce2590408301886d25c28062006858a5c983ce09f95ba020951d0f3cb461058446747948d09fc1da12d9d0e84a406308a801a014839a1b4856212d812e16288fe23e897625784420af860a1858e1a3879bfe7078e76398968e01883f21248ba62a88d7615b808e1879e625e08b023288ac22cf8d1506bcb46164815723f9fe1020c20e0d09e29018c56225d897a198812e12d84922a684d659495a201881da0fb950d018c4b6154401b16281ae006954e08a806257686221668e8215b8aa22a785a270d84d5018c01a553804e06b856218584b604b858a23e8062588968e3938e563678dd636c808251c81e211682c203a81768ae87fa21487ae7ed960d020c4b604b822a05686d2581848e16288fe23e92c614b8b023288cea020a32e58440835a38e4e3e68e7e11784222c88b5e34b8a96601861e15b406312d848e056806202080ae1648be22ee83cd020d612117954e25e895e51c82f6122a159018c062164401b06b856212d848e05688fe25e895e02083e200686125d18b122d18ac20fd8bba0bd987a14c9111006c1ae02083e2162897a25785fe006827e2d183f60bd81550fdc46a747415716285fe09f856225d897a055865e1878b4612d83f612f85220b0954a1e5878e4b183b248d452307684b604b94ba51b8c5a08a856e3a28e763a08d1a3978e52152849209186ae2a48c7912fc5fe04b858a105845a10294ba51b808e316804e08a84be15b43f744486fe1e3912d055c4b6123815a25e895e05580ae0bd8976257930e11b83b234491124ae868e4b0427f07684b604b88fa564978e0138c5a09f84923938e563f78db205d885280c976a2b9891231f427f2eb827e5e0401b17f81ae02083e21b486d612d812e23c88fa00685b651795925d6978e08a8542187985e3a08e520fc849257597822ed87960d0851a4b591d64af8b8a243a0e1006c5fe1b4856212d812e53f953e54a9546013822a2d18522187985e3a08e5200683f212483f62e983cd006c40a023801916dc4b60e8a12d150c54214897467289525150d52a7289759148c52272883ee575452354f83a24c343ef1e59cd50f8c1ae158897625e8662020858a0fb842a1888522150859a3a0a2b6004822a0f8958a38d9c32203459b38f8e52163c4d62a685a1))) (q (q (ReplayFast.packedGroup 6 0x17f8976344803a4ac80ca17f88fe004800206084fe05d803a006858a05e977256297825bc97865c7822a3168ace0f88f923e89bfe39d8da28ad9c0e1879662726846a54e94ae0b0900905ec01200084fe74640eb5e18cf65c740cb23e83c213a8be205d85fe23f8012000818213f86e200e801a0568a1a281888203a80ca216976a5d796ea5db97122ea8b222b28c5a33d8f61032d22e2578976344839a23e92da4b783ce05e978e5df976e5be8baa2c88aca7c48bee2018faa52e9bfe11a8516032417b33d83bd03ac15a2818a1a220895e25d8d1256080ea565956e33d92dd05dc03a0068012000815a1628a1a23f897a281895e31383aa220817613f818217f94b20bd817a13a922e11b827e564946e55f80ea2ea83ae124427f25d897a19882ce52896ea5c4827e59642cf23e885a4b6911e24483ce0b094b905ec95e25e82f60ea88fa56294ae5d896f25e1971e01389120b0a2ba4418dd211b97ba59841770568a063138a1a0ea888200e82ce11d81765cf973221692a105dc2ce31383aa12f94b212a847601b815a2818c4e28683aa220803a006830e564958a55f954a2b7805a0158fb23ed9c0236c87b61fe817a4138176081812a53f42cf31383aa00e801a0b3848e0c3946d123cc4e0ea848e12fc30e03a448f1388c4e0ea801a0c3959256283ae55f8ade01643af00f81e23ea8fb66ff8db286c8176555812a11b8b3e71694fd0b3d73e52595765d1973213a81e200f8ade216805a3ec8fb67008d9e36c8fae05d800e09180dd09fc2c21889119018c50e4b1403b00e841a10a95f600e842a09f803a10c842e10a8012000948e5c084fe52c971500ec03a105801200088fe55580620e682ce12a84e213a9bf659280ca598965a0608bc62c2963e40096410b3c06200e88fa0b39c220ea965e20a846251e42cf00e82ce59880620e6955600696665968ade216805a3ec9c0271e830e03242cf018801200085064b1406300e95da1109641016cbaa73c403b105801a004800216288fa0b3804e00e806242b8b3e0169c860eb8442111948e83d971e6fa848e38a953e5da8db204a81da2168175123c8fa83d858a2b89bea2ea8e2e3ee8bee21697110ebcb3e0169c8610590ae23e962254183ee3ed961a2ea848e583a0f60eb448f12384932b78bed016c8fe01643ef076812a01388fe36c8efe0fb960e1239c7a05d962a7218b022f18ac1123c85a31396190fbcdb2076812a23f88fa2be8ac22f19c8605d88528b1406300e83ee01896110fbc44211297150ebd47211695f5017d5fe110970100ec3ae0fd83ee00480020eb83e6105848e017949652b94ba13f84ea6fd803a528405f0fb848e00480020eb83e60b3841625e895e116970213f9bf65ca82f65c7971213a805d123c5fe525845a5c043ef0c382cd0eac8fa0ea43e723f8bc62c28ac10ebcb3e0eb845a11897150efc9125d743af2cf83ae529845e52343af10580120008aaa01b83d213f8b3e0b383ae0c397350ebc41600480022aa806e0f484fe0b3845e0af42cf0b38b3e560845e55b42cf162801200082ce0fd946e116956d0b3c41623f88fa020954e136844a111958251b90ae2cfa0f653f957e04a81da2bb83ae38a8db205d80ea016cbc6795401b016801a55b405b004800285b830e01641a313892c5055c432068405b0558082006858a01682ce12a95f6547841a0769d0e0e742cf01684aa05580820068012000858a23e970214395f654796425c7812a0768b466fa9b9e38a802a36c840a05d88522169a4e5c441570048002006956e05582bf0c39701055c4fe78f401b0048002006804312a9e3d006c01a004800201084fe4b1404300680120008bd223f80422d18ac20f19e3d010c01a00480022f488fe0558ac20ef83c62bf804248b41572cc8012000a16e0f981560c395260499735055d4fe0499581010c42a117965d006c0120008bd2010861a006805a05685360558b461098b1e12a858a240a16e5c8861e09d82be3869bfe0b39bd60f9c3e659242cf54995321e08ead09dd5fe0c3954d010c042105842a11684425768fc651c4043004800201686fe02188fe2f4804211f8b3209d40430168012000850e1bf804218580862f488fe2d184d62b082ce2c68a1e23e89763548c3e22c9a4d0b3cbd223f8b4609dcb862b0425300a9b9d021c78e4a240430048002016a16e1bf850e12a80822f4858a17a801a010847e109808654195da584812707696d5021c97625e86620008bd2006a16e0af8e1a38a9bfe36c812604a81da05d8086094963e06896ed094c85223e8622598885a5969b9e2c380221f8412725d897a198951a5438622021c78e497404300480022f485ea016a16e14384aa020858a23f8b462b09b9e2b18b0e00a81261028412105861e02182be3868e76010951a53f953a54b822a216856e2a896d903ad58a216957d010c1da0008bd223f8ac22b18041021c082553950658695ee58381da08a885a05d8dae36d8e7e3ee856e2a88bed) (ReplayFast.packedGroup 6 0x4a43c308b8d3e35192fa0218d2628383c21c0918a1bb9e0e78b92060f280fe068812a4fb824e0f843cb15e93a2159872e6cd43c3283822e8a6914508bc3ca08b935109cca2a28787ee67d422f0ae8d3e4be80863498a0e29c83c2271848e0af84be2aaa1aa09c84fe13588ae1f2822d13fd8fa23093e5135c24234f84d62929e3a37c8de613f943627086a24f99e52582921913fc8b62268a160a183ee4359df650544d722f941d09cca0e0f089c60ae848e34982be12fa1aa2aa9c6e34f8c164be80863478a7222184d6744850e08b93de582837e13f422f2718a262878a0e2328882823827200b822e7bb44ff48484fe430450f292888a37a9e3913fc28a7e3889237a89f278e44d72aa8a1e283a092774802e08b87c67bb44bf2838d3e3498ca6778a0922d0822e285448f12383c1124c942424448f5898c923499db50f0d2fa1bb82420ae8d46021827a12383c20df84910f0ca0e12382ba09e92fa1bb824235180865b183c20f8448f4be8d460ae827a1bb8242021848e124c9860f8448f351960a261848e0f389aa433448f1bb82423058d1e123849223288b612f9432487a1e250844bf29189aa1968f5650d942a2228de9124c6ee503941626a8659123c6ee26f848e487865a489448f1bb82420a29df63788dee3d593490f8ccaa0f843ef1a8a09d0f9c9aa67743e31c097e266543cf1bb90d619690cd0f2d1324be43c30df87a10efc3720a99e250ebd05645843ab28f8a7d021c0864be43a30268b650e7c4a60b3435b2c49de10c3ddb282142ff1c49d3d0afc9c673b40ff3498ce206882a62878a7227a89860aa82f60e39d2e03f9d1d068c2a67da865d05dcd2676781637da9d5d04ac9d273b41232769e7103ad9c24ed408703a80861b987661c091e21c681623519a0e04a81224d54163478871a0589b3a19b9d3e4c24163478871a3498d2a350812a4d599fa2e391463458696090899a7c0412b35b935222f88d223a933a4cb99c241d412334f8b963459a7e276838903ac0861b987661c091e21d98d1e2878a721c692421a49b3a350874e03a87923b58eda0728ebe37b812276182fe3d591460a185624d286622749d2e030957103ad2421a496fe347853a0af88c64ce88e62369326058932d021c7661c08d2634a8a2a02180ea33882ae1d2835604a8a7a89781760e581fe0b381a20f28026160866a84b9d3d068cce23498d2a06842cf149a04e4b141a3199865e0fe9f6a2b081a214c92c663584ce1dd959d05dcd2a03a874a28a82ae0d5a25e33880861b987661c08d26283835a0b3866619783fa3199f6a00c802684e8ac2068817673e83f609d417705d89d27759edd05dccaa16c83b605d92c50b3cce23498a1e29c866619780b61028c667da8aaa74b80260f589ea7ee85b10afd07609fc546490427714a96724b141a32c28b0216c412b1d987021b9808604a80e9060c6921519af905ec3b6149852a303818905dc4aa061a04e2c29aea133412b1d282ae34993520d891461a582427569f6a66040eb1b9930a19b8d2615e87661c08039021cd2628a961e15e86e61d9870236199fd020d9ea3b24063600843e6c3404f27a9dfd00ec5666cb401b0d0820e0e3401301380ea056801a66a801a162803a013808203a80860e78e1e398801200080621e29bce05d9525018c04e020858a00e80ea021839e3878e62153401b03a8012000806204a801a162803a013808203a80860e78e2e3ee88fe05e8ae23148b862dd958e2b0417b03a858a00e804e02080860e78e1e3988182153412b00680ea021858a00e804e020839e38b8fba004800248b850e1bf8c523878e623869bfe38a817a745975204a816a15781831e3971d04ad78228789763539c161d4832618784ee59890ae54e812a076895105ecae20608bf623e8852216817a5da41832b888fa2ea805a5b6885205e97121e3816a157417b2bea2c5021c0ea006801200080864b1817a1438c5105ec04e09d41770768551021c04e03a8176006817a553803a004800256696225868baa287897635392c61bf808658a8ada2fa8fb63ee8e7274596060608b962dd80360fb88ea22fa34a54141834a2878e57d40871bf88fe23e8af632895f62e5808505ec15a66a4177013954e03a801200080620c395fd03ac04e004800272180cb12a9d19013c01a004800225c8976257817603280ea013817a138827e0f98b5211a81a28b7987a8c8914105ec3a2013c01a00e817603280ea0048002013922e1418c51013c97225d84aa138827e6fd95765cd8b0a0f9973201383d22d4806e698949654981e265240eb03281760068012000897225d817a03a84aa060827d03ac03a05e922e0f18cea032817623f88fa32880ea560959633d956d03accea23e88fe328830e03a427f138822b13a973d068c2be55b417b0ec80ca05d817a068970105ed2c61388cfa5cd40eb5cd970233d9749032c176004800213f85fe032817a74680ea5dc41832c283e60f49c2e2d4417b2578176)) (q (ReplayFast.packedGroup 5 0x58e1aa314812b2be8af677440ff04880fe4be816287681764638a3e04a8dea37b81ca3dd9dda25189b20cb872e4f1412b4638d263478a0e04a41773498d1e28387121d0817667e812b1bb96563d5823a04a944278693bd05dca3e37a8dee0728f76704832d058c12203f92fa0218d2628386ee67e93fa26c865a4fb812a08ea285048c0fe4be808605881760488a3e09c92061bb9a5a89282fe4e84273048817605880fe4be827287681a909cc272463828a65f86a24d5427328f82421c4874206a86ee3fb41ab69691fd048c1764be816209080fe04881aa488894287693c106ad2fa1bb81aa03f81764be816209c8cca276822634542730dfa1da0908d1e0f089c21a883ca35683ce0a29e5237781ca3ba819e7d382720ca84910f3c6a2270824234a91fe40e9e0a15996ca3a48de24878dee3a396d2176921231ba1650f2c7127c091e10f0c24248989424f141ab03fa1da05d81624be8a0e5b19c6e2a2827a32a896a2668d5a1c481aa1a886764f141ab0909f028619989048c1764be816203f80864fd920628381aa04893f906ac24225093a227086a20bf9f0105dc16203f92fa02181761c086ee8d58d2615e93a2886803905dc16258292fa03f91321d18175068d6d25094177463944a0f9943e1bb824234a8a26283a1da356a0864f0896a86a81aa3788dee78e83126a0815a1f28881058c0fe4be8086462816243a960a46f8a3e05d916e0688f7658291be1d1918e470822f26c9dd9068c16243a874646391c23a491ba58291be28f86ee3498a0e37b831a08e9cee25a8d5905dc08646280fe8764163347a1da45b80831cb808278040ff03f822e45140ff3498a2a2838a7203f8fea5709a922cc8ffa32c40ff4be83c235180fe1e893520dc8d4628a964630581760688162093921e24f83c9058c1a230581620f386ee59543cf37c8f360f298ce30c94350f2cc3250c41a3433899e0f3417734f8d463498d1e283812a08e81a20f2903a435817642443cb3058d1e0588c3209cd4364ed921a05dc6ee786416328f893e48986ee26ca28103fc3c208b8d3e3518c164be80863498a2a2878a0e29c93f646286ee28f80fe481829e0d5819e05893fa26c865a4fb89d204a8272265823a4f987e60c6a156225416334f8d2634a8a1e2838a7227a89962d080ba2b08b7a7b88d064fb8c6e8ce40ff4be80861bb822e46283c24fd87023518d260c983ca05880fe05d41633498d461bb83ca28393fa26c865a4fb8162) (ReplayFast.packedGroup 1 0xec67600e40ff1a8824a31c9989021ca2a04880fe62580864c540ff03f80860489316283a29a4d440ff03f91e1)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,58550957),(4,14524141822477),(5,7225763712521),(6,15418982744719),(13,34156429504),(14,6626902087068185),(16,62740013),(19,33484271257),(22,6561154026616150029),(23,7436843799831081),(24,4185964470067024423),(28,16315023723145),(31,61180557),(32,16389007903),(33,66975412),(34,50691743),(46,32130567823),(48,30922330279),(50,62215725),(57,4758337853920645636),(58,3717374948140400145),(59,4088545417140809),(61,8174409967804551),(63,8595173534886425),(64,13838559029393),(71,13766483845257),(73,3697732239498765),(74,16042431721685),(76,20493046666767),(80,8811378329066123),(81,30248877721),(84,27702433451),(85,20217631886863),(88,16386029105365),(94,2115545001960929301636),(96,6619136785666577),(99,14041896524423),(100,27425579149),(102,4511425704497862283),(104,10007782241630225),(106,6414426430520345),(107,15966047651884),(108,2002345645007969798),(109,7261747132046985),(111,17488091893800),(113,27690344591),(114,211743),(115,31316856454),(121,1343664735888346307371534),(123,2184733769604108),(137,34290916585),(138,4258834878076049933),(139,47276409436),(140,21247109770),(143,5624190618030067736),(148,62740103),(149,19252876685846),(150,1663094663863142257796),(155,2254617815286635663541),(157,16243074091068),(158,28501422229),(159,22565642769),(160,9855477985060881),(170,8672011196655782),(172,16930540708999),(175,4476100939863124116),(177,19248976242696),(178,10033596720490504),(179,25277581452),(180,19257708261896),(181,11839114384521),(186,21515020424),(192,3826312854203080847),(193,13766483780105),(195,17556008716478),(197,38140129804),(203,38402539030),(204,38402539022),(205,2290930274099019281),(210,11016497343630),(211,23029354343438),(212,34276195993),(213,13078081645710),(214,17557219560613),(221,30256738961),(231,16105633552522),(232,4229353627995663),(234,92324425),(235,6343645371852831),(238,8739762410117645),(239,13838566896273),(251,9859946361662484),(252,20493045356042),(253,30913940105),(259,66968787),(264,4440872849528330),(265,31182112809),(295,30914203275),(296,29980981429),(299,8315216172442157),(307,8316453928329261),(308,2180107440857894114828),(315,20218438504487),(316,31724750988),(322,15415744692776),(325,10351840919839271),(335,2996110820121608),(359,6626916070092853),(361,16791486146613),(362,34276195985),(363,74760729),(370,8776880610180766),(371,8600954972960825),(372,5851509436945),(375,4263158246042148),(396,10911423485731878),(397,31320526473),(398,8734904183321),(399,5588619561984085017),(405,25549431974),(428,9859944751048721),(438,1884960701038890131594),(462,8743776972319),(475,13033553433),(496,32805067465),(499,14872049166469),(501,7473132551356569),(502,8178469798251177),(514,13766481484425),(516,22553966161416),(517,3030314183400809050632),(518,8671397023421078),(524,2784586084132881),(528,8812479994763946),(529,16386830994574),(530,16383070510219),(535,4403444367905552396),(536,7432057681937),(537,4088820294521356),(546,14539544236957261),(547,6731298269631625),(553,203559),(554,16383071587470),(565,13288129500297),(581,11970670340647492),(582,11969020535539732),(583,45664479769),(586,16797136956052),(587,15147331848340),(588,16797136153241),(589,17139789556377),(590,8600133716494996),(591,7572182285841),(592,3786692899348),(594,2183831177381321289),(598,7642263195390348310),(600,17209454072986),(608,32123213455),(611,10079113488969247),(612,32542936237),(622,2649291673991519153169),(626,7188076605747213),(629,30256763552),(633,8142873914863257),(635,1090054038399410268697),(638,2649236575264828042257),(639,14038112411661),(640,2001325297820770319),(645,17281662946454),(665,1996073756165868687492),(667,16860475116164),(669,16783823131184),(671,47270115401),(674,30256771232),(681,26747205110884),(687,16313948932745),(717,8213862748890262),(718,8600951756747309),(726,11548799724179985),(730,24755145314344),(731,213845),(735,17144093698217),(743,33484804777),(754,8425243860378778),(755,24471752329),(761,27021411928140),(774,600766304713848006137896),(781,4602343636495081150),(782,2678969353654309),(791,32931145907),(794,8813030684322482),(797,65076833),(810,33350330548),(821,34291173566),(823,30254924441),(825,4169151857939541654),(834,65399016),(846,13449173917031486),(851,34291182830),(852,34291182782),(853,34291178686),(854,34290130110),(855,38275416607),(861,26734294993924),(863,4241209726855632538),(864,13665638520768556),(866,16317171194027),(868,2273100658525699920039),(870,15591569433),(871,203529),(872,207625),(874,201485),(878,7755433906367141),(880,14820604479842884),(881,146193),(882,217873),(883,24260260665352),(889,215833),(891,213789),(894,219933),(895,221981),(896,181023),(900,1173121464750333983),(901,2301059709731463063719),(903,201509),(904,203557),(908,1894047872303763972),(912,7317582353594601511),(913,20555726346280),(914,20555726346256),(923,30254925972),(933,38277527640),(934,159513),(935,7471476821518872),(936,215863),(937,16254790175),(941,204601),(942,11020968920664104),(943,211771),(944,17074515509),(947,4493056915609301650),(957,11442425605167148),(960,25028546304044),(961,27425587853),(962,850138279326084241416),(963,215881),(965,34290913496),(966,217933),(967,211791),(968,17136699139222),(969,217935),(970,66974441),(972,17479216169535),(973,215893),(974,2309849960151266129968),(975,17488091881488),(977,33476144821),(978,577218765406926042336278),(980,8989156283858585),(981,38140147765),(982,15102492042896458),(983,14785832694096970),(985,199535),(986,204673),(991,7508108479124121),(992,3392692393735379469),(993,201581),(994,11704364767277),(998,203625),(1001,39487557129),(1006,208749),(1007,66711776),(1008,188269),(1010,20075359784997),(1011,16036109831814),(1012,6677620598801),(1014,8950868644223501),(1015,203637),(1017,16798722609200),(1018,34290919577),(1020,7983292774453),(1021,34290887321),(1023,211839),(1025,2114913976719368),(1027,24601498756),(1031,3826100923738925065),(1039,58542121),(1044,8390129283606186),(1045,13035388441),(1048,20426554399),(1049,7261194133978639),(1067,31316856463),(1084,1587381983617755148),(1100,25455129),(1102,7258430177813007),(1107,6415945658827321),(1123,34290916542),(1138,7048439326118534),(1164,25953659436),(1166,38141975057),(1167,2994939627847193),(1187,31854777999),(1210,6696735056362541),(1212,3912961640909321),(1216,2713461424924689),(1217,30249679001),(1219,32125833383),(1224,31320001161),(1229,8316799010820748),(1231,31320527015),(1232,66711649),(1235,1660425018309095956),(1238,55989010989),(1299,74760789),(1305,8209522932124804),(1306,24471752335),(1309,12814753958238252),(1316,3908838338076685),(1322,15691170269833),(1324,31317904009),(1327,12674015933009960),(1328,5849894119967),(1329,16034767653517),(1332,45176461),(1333,15967257449096),(1337,31853726349),(1340,17549418652825),(1344,16930540702879),(1346,8777842682063509),(1349,5922471102452356),(1352,1913118077396995599),(1357,6677214019094),(1360,8776738735734937),(1364,38141979156),(1367,20218434833929),(1369,17132666303124),(1372,8986886527348377),(1377,13041432588),(1385,16249252829860),(1387,33464601736),(1388,50675871),(1391,50675345),(1392,34290913433),(1393,25951558304),(1394,15490522110117),(1395,4258307123239483448),(1396,22962928652814),(1399,25953386129),(1401,4475607460997318804),(1404,8671809743694991),(1406,32928516757),(1410,34284602015),(1413,13041436692),(1417,34290919649),(1419,27425327757),(1422,34291142295),(1425,13288402138265),(1443,20493313791498),(1448,12814753951930405),(1450,15594727956),(1452,25953921709),(1455,5922058382938758),(1456,13030928913),(1458,19253279091225),(1460,38138050577),(1461,3697732239499279),(1475,4402422312391178288),(1478,23376050819604),(1480,6627193233942674),(1483,7613111836422801),(1491,33193800340),(1493,17074032578728),(1501,24272759984654),(1506,20218434833935),(1508,11839114382980),(1517,34273574542),(1520,33480354509),(1524,4402419562538360844),(1525,12461489343624),(1526,1117687914056288315409),(1529,31326309001),(1530,31182098473),(1532,5781250957926957),(1535,1381111266239533025348100),(1546,32527967877),(1547,34291438249),(1550,23130348169),(1551,4229353632452111),(1561,20287171644494),(1579,14592593963652),(1582,2784866198105105),(1588,19529372825625),(1598,30254924433),(1599,9857682924400153),(1618,1108698586738673324548),(1622,38436355606),(1623,31181586473),(1625,21245010063),(1630,20218434833926),(1631,6673319342614),(1635,6909078241572869),(1638,15490521054360),(1644,11839114910345),(1646,10033602097852948),(1647,3429362619561045557),(1648,5439189171729),(1650,5849492766233),(1651,1173121464883232270),(1652,1659439578997860369),(1653,4088545416614408),(1654,2093335253306593809),(1655,16263457333),(1656,19528696486417),(1659,5849491717657),(1660,850138490570293909512),(1666,6677616672278),(1672,4494257453208291508),(1673,33480855193),(1675,4439649310555860135),(1676,3068225480511735821),(1677,34273581227),(1678,38540703761),(1680,13766353039497),(1682,7931148401453197),(1683,28507736745),(1685,17075377105061),(1686,13033564697),(1689,53303467),(1695,33484820633),(1698,51715725),(1703,7931148401453193),(1712,23376992438297),(1717,6625946055496231),(1723,28494080647),(1727,17549015993497),(1728,3418182885061137),(1737,32121888397),(1740,17139786148505),(1755,17141396750489),(1758,14038809516682),(1759,4475501975794968216),(1760,38419590687),(1761,38403337759),(1762,10915478740167190),(1763,17135753573000),(1764,33202208414),(1765,7048441742037636),(1766,10102938838250006),(1767,62740106),(1769,617593084668196723966164630),(1770,11687544348772364),(1771,181021),(1772,4439367835569164935),(1773,174877),(1774,4439367835577029255),(1775,13835339641494),(1777,10351428197436934),(1778,17549418640017),(1779,62215823),(1780,15147331818117),(1782,2291077966096344842253),(1783,12674635214932008),(1784,10527631930857516),(1785,4601991104767824016),(1790,32930621074),(1791,199463),(1792,203589),(1794,31452124807),(1799,199467),(1801,27432946341),(1802,31049471626),(1806,4186388964260782212),(1807,2143431572534744653956),(1808,17486879217319),(1810,20280848439336),(1811,3419216096809497),(1812,24472539303),(1813,34276210871),(1814,30914203279),(1815,25091211810856),(1816,11970670339856969),(1817,13096641922888244),(1818,2033040466503014632085),(1819,59091616),(1823,7049400704053769),(1824,20280848437264),(1826,31854777994),(1828,5478632319866641933),(1829,31588961926),(1831,2001853407536631311),(1833,185137),(1835,10080212026932761),(1836,17144361864838),(1837,10351222039006729),(1838,25682597543),(1839,104107),(1842,65392839),(1844,32808217236),(1846,13689750181400079),(1847,64317077),(1849,2784866600758289),(1850,20493313791503),(1853,16448427742887),(1854,17131724417160),(1855,12673603213488680),(1857,33484826825),(1861,20899189512232),(1863,30914203273),(1864,17075360851621),(1866,34291150495),(1867,8142874722520726),(1868,32123213453),(1869,28642218644),(1870,92324377),(1871,34288008375),(1872,33484826837),(1873,33484810933),(1874,34290903733),(1875,147229),(1876,2272252536000769239688),(1880,16317982791825),(1882,14868010840724),(1883,34290918633),(1884,45792393236),(1885,7983292774420),(1886,1533938094001367048),(1887,17556951126741),(1891,7982875947537),(1892,65400009),(1893,65376951),(1894,416168888682548992158728),(1895,17135753573012),(1896,15212553781407),(1897,3681845274126354444),(1899,33484817065),(1901,34289082084),(1902,33484820693),(1903,33484292821),(1904,17144094510261),(1905,146201),(1906,37739329556),(1907,38141985300),(1910,47270115416),(1911,17556278462642),(1912,34291436772),(1913,3417152224506388),(1914,33485083876),(1915,34291155639),(1917,9856644067895313),(1918,65398953),(1919,33484288183),(1921,65398935),(1922,34290390244),(1923,30256742041),(1925,213819),(1927,1127379273082170270742),(1928,33350342356),(1932,14661852410516),(1933,38138030097),(1934,38141979161),(1935,62740651),(1937,8326480947724),(1938,9891283660206128),(1939,4403548216751642792),(1942,34285388471),(1943,34290919640),(1945,33484826777),(1946,43108038668),(1947,22279223282185),(1948,7931631046311064),(1949,8326479101465),(1950,11425574425),(1951,42177687093),(1952,33481142455),(1953,5850970477081),(1954,10032021148561456),(1955,38140150297),(1956,38402539033),(1957,7930597024808088),(1958,7931348507765908),(1959,3241092923533320),(1960,33484812405),(1961,34290905269),(1962,14868009003144),(1963,66974421),(1964,923491852253352173572),(1965,2143214869714853450252),(1966,8742729321386152),(1967,5921439235773062),(1968,17144231342281),(1969,13839100103816),(1970,34290891957),(1971,33481125529),(1972,13078217176217),(1973,47270107673),(1974,33468273305),(1975,3970782161138690180),(1977,10317281478887464),(1978,1108699751950960316453),(1979,1163827537165161588665478),(1980,38394409486),(1982,29175148210),(1984,3100492875706900),(1985,28501406325),(1986,12389946037892),(1987,7047339814490758),(1989,1182643179877823745694340),(1990,17212682104501),(1992,8350535299437700),(1993,16310719302276),(1994,7049264363806857),(1996,3970782161124006538),(1997,15147331848213),(1999,15695473642125),(2000,14548702177541649),(2001,7931148401453188),(2002,8328098115097),(2004,7825802244214951),(2005,75001375),(2007,11771244671417873),(2009,8600477313896613),(2011,14864923570824),(2012,33193800328),(2013,10877042236038),(2014,34291184366),(2015,11635106588817),(2016,17139791915673),(2017,33484788377),(2018,29220562311753),(2021,32927468181),(2022,17133874524820),(2024,7444245549811277389),(2025,34291182799),(2027,14868010840712),(2029,16864779538629),(2031,15594727961),(2032,25091881586725),(2033,4602484628552957454),(2034,2092772303622670348),(2035,5851509451276),(2036,16313948932740),(2037,3419213677212177),(2038,17554396512951),(2041,17556546637028),(2043,12531135705625),(2044,108293663),(2045,92324437),(2046,50690111),(2047,8174410238603925),(2048,17557085611236),(2049,34291182829),(2050,11841933744778),(2052,33484292791),(2053,7047339142091398),(2054,12529670623366),(2055,1659897252730384916),(2057,2713671484325393),(2058,156459),(2059,8740317004098064),(2063,31856872077),(2064,15420046226005),(2065,16860476164740),(2067,12942121703469),(2070,548644650502140644844564),(2071,14038137640073),(2072,9859949053882897),(2073,2114917736126472),(2074,185097),(2075,496791068624948602080260),(2076,969608712437626052612),(2077,185125),(2078,12529670626952),(2079,17555471568553),(2080,14175577119366),(2081,17555471845566),(2082,2180902050222632630281),(2083,15147331820165),(2085,4403268670215775896),(2086,3392345773231579661),(2087,9859946764315668),(2088,15147331832453),(2089,31736307343),(2090,27417975433),(2092,34288027838),(2093,17483251630676),(2094,19526681909780),(2095,16310720352421),(2096,16262658101),(2097,18702045028872),(2098,15592368693),(2099,16860475116173),(2100,6624298947344396),(2101,15760022902922),(2102,4475924120346118292),(2103,28494080651),(2105,16249252828836),(2106,4830535838628321796),(2108,6678155918367),(2109,31328406153),(2110,34291178679),(2111,15487826472084),(2114,27432143497),(2115,10280714513697293),(2116,30254860821),(2119,8775843361131652),(2120,30254901317),(2123,32122162831),(2124,978832084474884268047),(2129,32136582823),(2130,16262660661),(2131,17144228720821),(2132,11971017158466121),(2135,1182800013585709351908490),(2136,24444698143),(2138,11497396838026),(2139,62740111),(2141,25168269071465),(2142,8072368135432852),(2143,27686616591),(2144,38138050605),(2146,7473132537416208),(2148,24467488279),(2150,25953383057),(2152,8775501788309145),(2153,14588969297037),(2154,16317309628629),(2156,20218437193225),(2158,38156941377),(2159,188199),(2160,8314513383508493),(2161,11549902595199558),(2165,74488365),(2166,34288009911),(2167,47270113357),(2169,4262747673738769),(2170,4474745514114585),(2172,22349963628584),(2173,17488072983064),(2174,8740317007768094),(2175,2584130318511991168525),(2176,65399013),(2177,17139791915668),(2183,17481641017928),(2185,17144231348952),(2186,32004741829),(2187,34290881177),(2188,25953910417),(2189,11407241090701833),(2190,2995972842213913),(2191,17555458446986),(2193,14539542489505357),(2194,3241230906703385),(2195,65886379),(2196,2272956331818542517910),(2197,15973836477092),(2198,2473829706062095981060),(2200,9293627406424585),(2202,17478938051124),(2204,45176463),(2205,16035841395332),(2207,25953398431),(2211,25953907345),(2212,27687461007),(2214,30256759449),(2215,14175577119369),(2216,17554933926095),(2218,5378642594998538279),(2223,13766481745545),(2224,65126592),(2227,12428480164175437),(2228,33484298981),(2230,3970782161138690185),(2233,2180107296821870860808),(2234,17140733536921),(2235,55448190486),(2236,22825489696785),(2237,14038137638532),(2238,142874867941986874932885659853320),(2239,28395928590921),(2243,34273575071),(2246,27418237485),(2247,33479290537),(2248,65392344),(2251,61165193),(2252,47399073809),(2253,3417152761375764),(2255,34291184344),(2256,1206513735508808806535335),(2257,66974433),(2258,14181890072719),(2259,5849895943705),(2260,38140147737),(2261,34288004767),(2262,33476931241),(2263,33479305909),(2264,21601972681781),(2266,4088820294521361)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26849,get4 s26849 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26849 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b34ac70c1935d299d42e35a9425243c90e23a8306299914a23788ea2b1a31e23489da3348d0e3458c6e2d590264689196676910d2b1c8de2348ac646886ea291902645b910e05a872619f85461464acf035a0c5299c9da2998cd27a88acd299c8de2b38c6e2349dfa1ba8a652b3c91e3d08dfe7a3448f12383112b1c8d277e8c6e4689026465816a26887ae7f28aa322f91ad0a0d37e4a890c21a58281299c24629993ae2a8816a0c48df23798f365c692621a982812a8d08a88e90452a7c6ea7a29551299c2462919dca299490f0c18a9e35a83062a786ea24391be334824626a9d7631b9d065049e8677e92ad2a7ca9e1d991c651493ca1ba8cd23669d9231ba21e77e9e864ad4a9f1878a9e243cd6a2434a9f79e91c52a6d3ca184cd6a4f042fb18483290a8c0c219840f30a880f20be4a973c38811205cb5620540c32659d2e0304a8f473867e47f4a6f75c9719299c9aa63f4a276899d1d287c7668b049f76e19d4e67849f322e9435261c16a56143070c1935525fcaaa2e1a25525ecce21d2950125bcc6e3708df1240cad20e843070c18ff61f7c0867de8cca3129a7d0a6c02e0a69eed1edc97e68043078d1830514ec0867de89da3128f150c1c76624187b607483960c1827a02185927de871230c853a0c9a34e0719162093913a641453b1d981d20e5853a8c38a6514ec1d21d9839628989f10c1c7b60c1853a2868c6e763914514ec76626183071ba8cca76487661ed81d20e589021f7853a0c1916e19f910d0c1c1d204783065f1453b1d987b607483962408cca76487de77e8b9631b8d1627d896e25e897e1c185fe03d82628068c2e0319f7a3148a2a2f88c0a0d2819e287853a05a91a1287d1928da919d25fc78e679497b2e584161629a02681870617f84aa66882622b58b1e7ba49038c38a1d1f7c6ea3329d923668c6e77e89791edc7b625f890609e85921c487660c9838a8d3890244a824e1f7497f1ed859225f874a299c7660e290ea289c90609e8246654878e653497f1ed897d288cf7637b955125fc92a25f89f324a87661c089f2458866e45b49f3241827a660824e458497f0918cca764a04225f8c6e75d47b71ed86ea27c8a1a31b8d9a45149f31d989870c989851edc7b627c8a1f2868c6e27dc6ea27d4a1b3428b722e09d6e7789f1927dcd9a43a49f31d989871d39ec91edc9861d287b5266c992314498725f8c6e3258c8a3329d928108a4623d9db67de8d1e2439fbe40988c646b88da776a2ce468497f3329d9277e914625ede7a49b9e864e9490f24391bd206c81a894497783982750cacf560ca8ff125cd0825309091254c9ea3328a720a78f527838a06265881a73249437789f7924ac7661bd86e5249ca120d2431b291831a3579d75243de7a4f0490b1bd9391240c6f645848f323a90cd22bc16a14647170a386821c99d991abc6ea1aba0621c59e49228c6ea0c746fb1be92c5098cb960eca25503ec26203e489b0dc95c5225c01e8bd48931bba1e9220c8be670943121fc08677b483b06987ea7f148330909df50c3c30e335482b8939f791efc7be00b8409203d7760ea48037c193451ffdece2e589ea8c895411fbc3861e947e71d2830e74a47e30e195c51f7c70265547cb1d183851f1c0867de47bf27aa3227e1840a747801e29947bb77a9d911eddeca164478309088311dfdb8a3a683ed1ddc9da7a9470f1d7870d1dac64e194a2511d7dc2636e470f8289c6a29b89390bbc9de0d8829e0bb46e71ba936d1b5c07a89d450b4a2850a4ad46d335a93991b3e0b64fa46cb2e580351b1c3727df4197007802a06546bf0258b2681b46b708487a51a4c04a652466b7298559196c21a1e944cf13392c5195c28a2478f2e1e681ca656462b2909c61189cc6e83244d33808331133c4ce189862a12d84d118ac6266b884e2627462713984ea12e9891185c24225044db8cb8661130c4c25fc99ae1369859130d99e870984112bc4ae13044f701b94b28118d09131c73667244c313084c613d9a31131d86a1319889184c9ea31b9dfd17dcb362e8444717d986e11197a117dc4421169795179c0320098185176e1826eba1dd175dd9204745b716d98a9170c2a63c845bf1eb961516ec6a209089c243c45b763c84de61d45b31d09afd168d1464c291e248f9349166c2f20a697210acc6562d184061028ce20ac4593332808635440fb0dc80fa0ba458f2898d4622a458368e9b8115ec296739456f5709d7e3fa454b15e8c5e3189e650c0e2920c045430a59a0914ecdce7fd45270229645130c4ae6949ac613098b5148cdfa5b4451b79a8791143c27a62b860d13fc9e23329ec1135c9762f29de912fc36255944931bd824e3d5848f6ed9719070c0a6228820a070443f2b780561ed41c305281c10f9cad611583a50f8c43e00f8e310f3c9ce26543cb12e81de04ca02a15443c332789290c3cd2634a830d0cacdea251a2ed0bfc72e6724273090869e674424b0089f0905dda567d94123273812a3248d05) (ReplayFast.packedGroup 6 0x7802a7d18232857403b23a88de27188d2293854633a8766666829a24a87026df914e00e866e167824a7ca9f3260298c205a81e246886ae500459f39b9a4a70998c2167816a4df466f19b916d00ed026424803a42046832718a4e0f0830d18ec23a55445cb66e9dcd148c5221e441f703481f5148c5223b9457b435942a6709435151c1224d5429b0ab8ce21d29d2a8d58a2a57c83550a0c8be50d4273782a005060cc0606041b733282723268c8618e412306d812222b8a6a27682824d288fa09b88de22f9dbe1518cd20a99ece20686628c8829a6fe454722f88de09b88ea2348682478872a172907615186f64df93664e1857a4dd45471ca854616080e9151d3ae4a8937e1518e11172c8be23a89da1d98b9617281c685f99361e399291a0c26e24a86d227686a61a588de09b88ea23486821be8ae64bf872238446d309b88ea276868241e46a71a588be09b88ea234a22e1ef907a4cca02667093b91a5c26e27691e61a0c0868cf463b332808680042832768766666828218ea35a1a0463b0a08766666921e4ef86ea234942216088f10a0c6ea1d9999a51186a61a587662769e72283999a0a088d250888be1c69f7a3058c2630b9dc2237863a44f46a727687666669e5e51146971d9999a4874683487872a23791ba4aa940e0a29e921a99b990ddca4e0dd463b7a4a24a38393727e2938114bc53217f852d0a0ca322928a8a7a5942109cc9ce324a22509bcc9a09b426709987cd09bde0624d41830f1852d051ddc277e412306081221d989520d89b6e1d48145048c96e06088a2048826e234a31e3d1892a41d82721c792fa09f914609086961e48a9e3b78a4a379828109cd1c650b92b64e68a4a09c426f29389da23488de22f863a1a0826e1b4463b22f90da1ba8639184cebe79f426f326861209b468323788d21d986ea47193ca50b941a0a380d226fa35e1c0a2f918ec8d24308a4a23790b2409909218e86823269cd277e823a807905d048ca4e2768cca75281220219e5e321a0011b4d30a4be91463308a624ce89ee4c9466f4d993ae71f86f6090869605a900518eca62409909242090ca42c8cc227b461304a8d09068d42e506943a292816a03489be3c2418319b8d6a06d896e19b890e2738d2e1d986ea06886121c090d22a6a35a4e481824ab46130688f4618441a31ba8d2e1d9861e068875218e87024e4854a66f463b1b481a31ba861e1c990d218e8c9a46f868277e92ae03385461c5879226f8eda5048dee1f081a118ec63a46f46d30a7893519bc96e1d988a22739eae1ba89721f4866e26687022a690da1b4a35a06092b5266db322a6466f1f4829e2289eae1ba876618789364e68702159866e1529b2d24dcc9a24d47d325c8a3e2289eae1ba89ce25b87d24368a9a471a35a3d1939a09c92b51f4c9722289eae25b90da4719a5a4e687d23269dfa50b9b024ad49732289eae51449377e0826a24d9cfa5f98d0925bc8ea22bcaea22b463b34b8a9a4e4868218e490f34b8766242e0b650f48af4d79eae228c1b64d247d31ba87668818c9a7e09dfa3d1823a1f091c62a686825148a3e887a01e4ad47bf1bd93991d5ca4629b41b706d9355124c30637a432b05a9fcd0c6c16a08e848d0c1ca5e7e842fb21690bd06dc1b62438ac60c182fa23488ea1d5872a0c686f60ca8c6e01386f63d58dea3c781ca53089724eb9f5e12493b622d93a50c6c75624187be0c693651efc8ea3309b860a59082237937626889fa1d6c8be4e147571d591f10c6e31e86883191d5c6f609388ea234921240e816a123867f23792090becac606d890e0c18b1a35a872a242867e0be939119fcb164e4431b27aa3220a98cd21ef86610c1cac624381b60c18af623488ea23788ae1ca867e0a9a31e0139ece31b8b561d586ea0c6823a73e80c61d690c267590b11d6c04e33482a61d985461d6865e17a9b051d5ca4641792a24a5816a7189bb6228467f0c181b62438ac62bd876622b88d223788ea29189061d5896e1ba8b621f48d0a31b9fb619f89f51f4c72a2418b821f4867e42493a615187ae6c7467f1ca867e160a18a6d4496f0c181b62438ac62bd88ae23a88d225b905e49b92a21ba858125bc9ea8c888d223788ea2918b9676b9dfa3318c6e32586ea348896e26689f742493a65b49bb6718499b27d873a4b18c16266496f4eb89f61ce8ac24b18c162fe8c5122bc8d223788ea22ba31e0139ece31b8b56473921240e99da48248af2348a463cc896e105921240e8a8e1ba854622b496f23488de29191ce484903a48286ea77e96d226887ae25b4b63234932d27ddb8627d8e064d690c12b9d2724ec90964ea8ae65b44b433338cc62644b337eda2021f44b1b35a92212c5d4c24f04b0f05a848d1bec54649141b724389062bd86fa0a783627838a120d288be23788ea0c082ee7e681b51bec29e0d89e0e284834a6db88de23a89ea12fa3227db80a64729dfa18087b609886f92bed35235a935d2bdcac62bacd6a4d44ae71518dc6)) (q (ReplayFast.packedGroup 6 0x5e9981a21698111a5c1e263998e21a59885200c8025e981da5ec45332488995133c532133481b8b997a5200c1de07898251f4c1e260747cf34589662d447c33429f7a3328d2668847bf045811e27a9bb1118c46210b9aa91eac42a602479f1169a990e4c3420e447571d592b11e4d7fa60797ee1538e6639788a6707a2a91e2dc4a86c478707797c91ded0d635b90d11dcdb5e64e81326b6475f1d798161169b411d7c46211798091d5cd6e4ab474b5fe981a04c97b11cad80a64c9b460f29acd1c9dade6059b660f2993d1c8c42a697471f11098091c6cae221488722fb9fc26c247177459aa1137d7de13798191becb222ca9aa91b4daa63f28e1e398854e1e39a99154c07e1a698123f28e1e398854e1e3980914acbe638d43471be9945011c4aa09d84f204f804658095fe69d9a6e2ea8ade2fb8faa3ee9bfe39ca1b21549d1668a99160d19a69011c4aa09d84f204f80465ff8e1a38b8e1e6ff8fba398a1b21549d161b496a25cf97426ab9b560d1e16a0d18529039c80603946f72ca986655746972ea86951bada2a6a384de6ab46d364e99466508aee51d40771b49a4669b9a5e64581de01285520248e6636780de0b09962669807608681891b4c4aa1b486ea086990e1be99e51b4c0466d79b3e6c2993a2b8878e1b446eb09d84aa3f28e2a368804604f86ea02486f603786fa6be82c26de99711becfca3878e6215446f712a81de6c492f26c546eb12a99464bc99411b4c1de7ac46af6be9b166c18d361de93191a6c0ae11c86991aacef679b46a7147821606443a72099c25001d68e00183a5039c04a2b480e681a94bd1a6c06608594651a5e1b286f843d154c1de15445176ff85151a1cb067cf40a32cb80a20fa45370a785351a0d066476466f06684a5179d20a1eb921d177c5de50b452b14a95a672f8d7d177c73648445cb05989fd169c5fe17e8939167c03a29293dd158c5e68694547277829e7a6451b0199c39136c4aa1c240c340f80c10e6c85a6d6414323e81410e0c2a63349fae86884da7b34357826984d0d2c68e47a43270c9904a03690990c9c0d203392750c6c2462c342f30db879d0bbc37a1ff429b0ed897d09fd802075992507ccbb202581e72ca83ea86f8c1d048e0d2637403b00e812228740eb2918a4a50840bb091875500ec54635988ea41d80ba00e935e03a878a22f933a23499c24cb40eb151871a29180ea338832607489a60a6876622f81c685f83323818e0e37b8b6e37299e24b181f2105990a0e089de07988d2648937e5078cfa33c83b264b8916644982e20e8c3907cc1d222fa17e1c683323818dee23486ea15181f25b486aa4a840eb0c981d222f81c685f88d203a878664840eb858832615181f21a180e907cc1d214699ce05aa17e22c932d02ec03a0e691e202e878a09f81f245189de0a783622349bbe0bc932e0c6932507cca4615182465f688de4c940bb29180ba277829e0d89e0e2849ed20d2871206781f21ba8546269879233c82f208e9d7507cceda3b88dee37281f2031a1ba0bb40bb158930a0ab8ce21d29d3e74aa30e28a88de0d580ba2a18a15158de7a451439b48a86ea151803a29189a615891c623488de22f942e506943a05a8b0e1eb823a0e68f09158c54600e8a4609197da23794190e6c0c60bb403b00e93490a6c03a0a688ea433803a0e6829a1bd88d2220942114dc926783439b0e685461a686f6162803a048876632a870214d8c726d345371d9858a1c0803a487803a048858a32a86f60d88802687439b151869a1bd803a048934a2698a460938c72177a05a158839a162827a32a85a514bdf2a6a745232718a4e823818a0929a4910fcb2a30843e701183e50f0c85a10f437707e99b10d3c5f2748433f2919ac10a6e14a15142672748265048ccea04842332ae8e1507bc14a23541a733aa1f900ec03a71b41a329389c614d852a04f9f3100ec546359803a068836248a837643688d208c88be50b87721e2943a05a81a607b423300e81a20d8922a0dd90da23488be50b99c250e41430509f31068c5463598766666803a1ba91c629389c6151836a43688d223788be50b941a0688a4a1ea9f365f6403b29389c61d988d2237803a08c836209aa2da1a09eaa1d3423323485461d9999a0a6930a4cb8a4a45189c208c823a17242331d9803a27188d2666829a29388de1d79cd27b7823232380261b88586182423315189c623488be237834e1d9803a666829a4c2932e1a18a4e1d78a6a23e83c28b6868208c87120cf8d4277885228948b36120827d08cc766666803a1a0833a27188d22378a4e7b780267348c8e69283c20a6875e08c434f23a907508cca6a23ea00228b9e0a72f8bc25c8852e1c1403b23a88de22f88d2021803a0d882320d391e2858a17e16783321bd8e0e4dd93864df8f26574459f15180ea32fa0266e1829650789ba50040eb47f80ea4eb434f40e909243090ca42ca16285f82960d395d108cc8de22f89c62348a4e29a88fa55ca0fa30b87f6) (ReplayFast.packedGroup 6 0x559cda650993e0fc8b2600383e9055dade055991d1c8c07a00e872210781366a2818a21486aa025854e3998e622298f863e983ea3c09b651aadb126af9b0e6c28aca2eb86a9107c07a1c8841e6c499266af9b0e1ea8aca7368bae360441f10787251eadb122a68b266c345571af875601e80b20648186233802a1e78556044479f12180b11d5c47e02c475335388427824723600981a5fe854e3998e5e39888a67078f861d283f204d800e06283ea2148f011afc0b22e5a2c11aec47a02c46af1ae99e5137c4de60045ef201a1f279b45572b1a22e8b041df077a131117db126a39b0e6be99262b28b15110d6ba5ad872110edb126009b0e6c284332b2880601286bd10ae0a68d2441f7128fa50f0c1d200e87a61e683661c4855a39a8f6a473905635c4347089850902cc0b2490404712a88521e9879a13c807e21d88b2011a34a69e83466d84063018843210b981502cc0b20f0841e08799b5107c3c26a3879e5fb43c310780b20f0842a0879a01106c21e1e943c308799e502cc41a02c83c25fb806e593964a6a39aae6a6845e6aa8afe52c932212a858a10e8cea2e4811e1ef826e33f9dea83d9ab62e98ada2fa8fb23f79c663208c5a22085ee6a5443b10680b20f097ee6a69a8e1179aaa8b0964a5938afe01b80aa1e9883604782e617d43c302c879e6a340b310680b20f0841e10e843210a806e1e997025c19b424c88b9204787be09b82de33f934a83d99826d389126cf443b5ad96ba107806e1e99afa10e9b0e4c88b9204787be09b82de33f934a83d970d0f0c0b2106841e110875610c842a6d084ce01b80aa2bf94b24c884aa002803a1e687a66309b465c081ee64c81da02285560e18e660b99c0217d87fa20b83c26cf444302c841e106844210c842a6d0806e02a94c62bf86d6002879a1e9970202283860b9883617d40b3106803a02c841e1ea86ae10c842a6d0806e2e4811602998c264c81da42a46af133841e28796b65ae806e2bf8b921ef8cd23329dea2f487521ab47ab02c841a10787aa10c842a6d086d62e4811e2cdc9ea7a98ac51eaca1e5ad96ba01b8b921ef8cca2b140b3106841e1ea843210a9b4201b8afe52c932220d800a04781167ae80b25c082da68047ab107875728796b65ae806e2bf883604781167ae80b21c8c2da67944436c49afa01b843a6c38b36312883606287566c5441f107842e1ea441f60084366be441b1069a8e68a84426a6441b1068722691441b107841a6be40e302580e12d4d88663084365e945d769f85d52cdc8368af4b2f2d188ad2c6cd16278811d2c5ccfa60f4afb02681e52b8db6a73a993d2b5cae260743e72b58b260f997a5115cafa66d44536d083e6602444f1139a725f78466697444f115844e1149815115db421159809100c4061008aaa00783d12c1c06e0fd80ae847a3210d6ccca7de8d0a7328b520d64afb61399a62b5cb262b58b5e81da10d22add9673288aa23b4af7100840600a9c292bae24e355484726288452b9e32210443e72b584567b983e5163c8ee04580b21634ae35fe9cea5ec4ac72be93150f3c8fa0f34abb1038a7274f8d5a25a9f51202c80a22ea29d2a7c7ae2424a9b01e962e064818a6af84aa04d8bae54899252a3c9c61c34a8742a90d635990d929bcc2e3098c321e9814677e879a02181b61f2821a19b84cd299c38a6794a5f77a8b9d28ae21e504427f09f98a5287db0e10e9af9265cc2e3099de279684a672f9e3e00c814e0ec857628b9dde2948ca91cac72633e87290b6c2e60b68995285c21a571496f30b8c323098a723428f1625b9dc206d895e133808619bc8da295866d280cc86750466f054866d1f2e22e1f2453389f9ece0e142b730b8c3229c8bd216a879a1e99c563528d460dc84a672f9e3e00a803205383b20ed82b61fd857676d9dde23f8caa14c8a2d259cc2e259807a104802a00ba00a05e830a258893527fc93a0ed893525dc2762f48975223c4861e6888e1e949fb27e841a10c9a7127eda2a1129aa927dc4aa12649ef2df8d0926eda1666d96d664348af2f4849e12946cf22b87ae1b3499b6d6993a5b59aa525cd8da07699391a0c682643496f770a0cd259c50274c495333e9bd91dec77a42a493b68d9cf524dcc3230b8c2629c9db67829de223fa3411e1d74212e9681000d73e12e80011b0c75e1ca87261e38cfa4a146bb1e1990d146c51a12242c3105858a17c86c21ae9af60b08622600846a6a3492b01b9515249d00e198491721683a66c247572ca8755243ca664f747572148baa531887212a85026c29abe2b78bee3ea8fba7078e4273a8436649880a600474f1d592890fecd2a778a0860fe874d23cd2263589229038c03e03848d72d49fe5043c14a85a40ab02a810e0b687a514dc36214d48af88793cd228cafe127840a007802e89d83d20c284a60028bd628b869700494dd10fd8da6d898126d7993a13a842e280405b1a597a6606981e20698125fb8baa2b7843e3f08059220dab66a9891265a483b))) (q (q (ReplayFast.packedGroup 6 0x6aa848611f808e133988607b84ea646800e724408f11f84861e98416026401b0058cea0009aae6a3803a02c841602384f262184ea0199aaa0039c9264699b60068715003caca003408f02380660009aae00e80b210582160428755023c79e019c0162e580b1005c0026ab9a8e00e80b2105801602384ce13c988613a80666aa8aca0389a9a07b8cfa6469c92003ce663988f9a3e18b6a2d787fa0038f01038c00202c808e12180676ab9a8e62184ea13c803a10584765fb81e21578e623e18066216800e2099aa5026c21210e80e204d888d023c0026ab803a02c8416023809a085847e042c43a05580e36a39a8612e991a3918131026c0026a380b2105847668a86ea01f86d1023c0b212180025fb801602c847a1e9821a02c807a0009aae6a3803a105843a6a184ba0f2991a04d818a214807e3129aa66ac8ade7179475005c0026a39aae00e80b21bd801613384f262184766aa8c526a681c233e991a07690a623988da00393d9005c6f60009aae6a3803a02c86be6aa82161d580166a69a8633e84ba4b183b266d936a0e59ffe65a85c61659ab60d39a95005d62e2368439003c8522169c266a94003003801610680b20008485019cbf22a48bf5000c01600084f202c87a6003803a105820e07488da31283a601987be10f880e1568e6236a808e5ec878a651408f0159c9e83a885a6dc40676c498a66499b0a6c589162b7978a2ea8529003c01602c800e00084f2133806601b84763428b121e985321e687ca3148bd229787620d78252044406702c95ae003c00e00084ce02c8c52038800e02388520008c5200580b2105809a0e8806641d409b13384166c49afa6c399262c98cfa2b2809a2d78f926ff9bc618786226bd9b9e00c9e3e4cd8575023c002133800e31480b202380e30708485023c00e00084f200580b21058486842808e0e880e205a8067076816664f994264c8b2633e8aca01940e31e687a60228f3e0e1810a6f9409764f994264c993a33e82f9023c4166c49afa6c398a66c28b2633e8aca21683ba019cb5e3e58f862fd405b200827d003c0161e687a6003a34a22c8002133800e052801613c80b21e9879a0d081ba023a34a22199660678b9a1c4847670980960198c4a016406741a907241b902e29289b201940972e684f270984761059b1260098a66c2891600f8ade3129b162ca8baa025815e05992c62fb93363ea9bfe35d8aa672d8c5615a861e15f9af5025d0be42e903626c8a3e019c4d2776400f02c801600084f211d800e019880241d406713c8afe11d84ce10596ba5ad9b1260098a664980960758f3e34b89966c58baa079400f02c8b9a00084f211d8416003800202c84f211d88022e68b762bf8c4a23b8f3e60ba2a22119fa5003db126008c4a23b9b1622183f1000c0b2019817e11d80161e982121e6842a02c841600e806605f847600580021e9821203888763148d0a2c4843a1e6800e11784aa1e1808a802838604e84d67e1417f02c80022e5847d019c0b256b800300583ea1ad83ea02c818611f80021409839000c01602c83ea00e818611f8416038800212a817e223800d000c87601992c60dda00a117813a00087867c5879a3148d463ef4187019801600e80b2105847609d87a61e6813e07ba05e06184aa312807e107808a153838639982de388998e5ff99167279a79107db126919b162ea87190fac0b212183ea23686ba107843b04f8502802441f0fa80b23128b863ef982e1d443eb00e80b210583ea120962e10781d22398202709843a15687263998e5e2299c1e3e98749107d62e01e819206284aa04d841d0fac0161e9821a0fa443326b9a090fac0b21ae807a2e6818a04d8c4a23b884a81f8fbd0e6d82e353414f28b814e6e740e3064962e82a84aa003401702c84160fa84ce13c839a07488e68b08cea2e58c522369c26005821e08299e60e880e26d999422409b5d038c4ea26e4017074803a10e8432005820e26084aa1578e663e69c02367881a038a08a20b9b5a2c98aca2d7482f88d9a15206d8166048b26049cad22d7401710c803a005899a15780563998e623678daa04980e22019b66896993d049d81604997b1005c81a13a81726d980166d7443363798e25e98432636480f720880d1efdc821ef480f1ef881a13aa1b26dc47bf5e9a1b2639439b0fa84f213380b210586be3148bd21bd81c20e69dfa31b8b1277a8d167e189ce0e599e60e88722076990d1c8c03a42890167ef90cd0e6cc5213381c2305803a0e688ce22c87221de83a2076993e64c8cfa4fc93d220393e10e8d8de63898268348aca0e847236c49afa6c399262b28cfa0e8439b13c803a84287220e689721ea81da05a993e64c8cfa4f647ab637982683489010e6d09e42995ce33e9b660e698dd1c8db126be9b0e62989526c246f71af879d155c03a428907e4059a5a42143f32ea86f50fac3ea1af82161e743eb00e80b210586be1d5855612a85021c8800e055e0a68a7400f117854e3998e5e2299c1e) (ReplayFast.packedGroup 6 0x2c283da16292c68b080c61d9a10a04f8f923e79bfe3ad8f6a02784b605b9ade6b38cfa50a409f53898e662194da07a98de630997a02884ee372a0d208f809e18b8d7226d895904fc12612d9ae66b69ade6b386fa2b49cfd049d8e663698de1bea0d2049413b6299b0e6be8cfa0ee41330189eb65fb81e26a3411721e86a5043d8e6621989207c97a502fc0be6a3410b2c28c0a2fe9e0a0388d4e2279de21fc88ed01ec07a14781367c8407f01f80de11f40e378288d5037cc4e00040bf6af9b1607c980102cde0a0e6407f01f9241025cc12024cb028b4407f0008c4e01dc9fa6a39ad66c3404707f8045001c54e3998e5e3889c1e001405f0d599e5015cb3e2d29a26012cb9e146404702d83427dd403f1d79b0e6be8466600400300080b2011803e01284ce13ca1462cb88e62319e3e71083b624d82b62578a6d012c0b2196803f00080462d180b2017807e1e9879a02f84ce8518bd278f83b600f88b27108ac21f288fe265403f017807e00080b2011879a02f84ce78f83b601d8b4600f87da693882222e88fa7109e5a3529a2d00fc00202c8046017807e1e680be1339e3e12a846a01d87a610a805a105803a05e855e3988daa00f97a65ec981220e805683a403f00e807e105805e000846a01d80b21e680461e9842a02f805a1339e3e12a817a1578e663678b46061803e1e9a27e14c83860ae80de0248096609403f012803e63640bf02c87a602f807614c9c563ef40bf017843a01d80b2000807e1e680461e9842a11a84162d1803a104800e22584aa0ec885223388b221a887221d80be1d1808625940bf02f872630f8ba63ef8cea03885ee64e81de6b640e3606874a6048ade6f840bf1aa980101fc0020118b4601f88ae133407f01d80020118b46102889621d88b2003802e00a840601783f601e80b21e99c5689f853230f830a2ab83d600281be2f2875e5ad4077017800211b804602c87a61e6930e8cb87421cf865219383863ef9cfa7e59e65017c976011c0b20008c522cf804611b8afe01d805e23188e6236814a2e8a19a01f84ce08881520d9800211b8afe2cf849e1e681ce4cf801e00b865289d83d20c284a6751800a2f58a566bb88a23ce407f5318a161b5407711b90ad017c00231480460388afe11b80b2017811610e805a2bf846e2cf87a6073933e02fa27e0e180762e8804e7e59cf901dcb923cf405f0118c52000846e13394c61b5800a2bf8b3e41480b21e9879a073933e02f889689f865219082a2233838627a8ba1011c0b213c865a09d80b2000805e1e9879a0118342043404713c8276534841601d84f231484aa0114077314841609d84f204f807e01d8191017cc5200084f202c81ce4cf80be003889612a88ce04287a6334a27e0e189ea017804704e8046107405f030805e5ad410b09d975683940b300080b22d1817e2b18a7230c8c2605788e6236810a24e815204c89fe0ed895e778830e72e814e777892219b413304c815e05f84f20858489042c13205788da23981d202c8ac6309817e10580022d1803a09d84ce11a807a7099b2605e87261caa2c20519dfa81184aa042855e3998e5e3e69c1e2da88061dc417b60099266be9b0a6c38cfa1a4415f02c8ac630c80022d1803a05ea16e05797b6061c252104417b02c8ac630c817e0008b4600e8276133846a01e9b2605797b6104802a003889605e83b2233886a21d9de20c38936258833a1ab877a88b855505fc13200080b22d1803a84b8ac630c9d1e10284062cb801e00a802e5ed8276133815e23988da086819605f83c625b86c2299825a0ba417f2d1840a00a8c32309884e00ba12e10197b60c28ce200783d62b09de224d85722588c6a295415f0e38681055db0a2019b0d04ccc4a02cc03a0008c522cf80b213c846e2bf811604c88e62368ba20e9834605281ce4cf801e89d8f4624386ce573883a1169b09052c46e2cf8afe2e886364c8821e6909d9e181804d04cc00213c846e42b803a038805a42a40e311b883601b9b9502cc002314807e1a680e204f80b2236820258b8ac604c841660ba0fa806819601dc4aa01d813b1a6980215497dd04ccac6038813e314800288f933d02cc0e204f8002314869a10e80b204c813a88fa07904ec0023148132038843a1a68b862e580b2103982e0c3a0fa58e8d4e25a898a782a01a2f688966e4877a21d9ba61ab413302c8002314869a42b8f2a1de86ae0e397b64cf41172cf9de283e933d02ccc521b28c52038800200e811602c889607340b3233850a02c90a9045c43a1a6980213797de1c78551038c002314869a2cf803a09d846e01e94c62bfa27612a905212880e207488e608682022e882260d18a2a045918a0368109045db8e27a9f72364410b6008e4a1d240e3314800209d846e2bf8ac62cf9de21d4a0fa2258fcd02cc0d628a409b7b38b19023caaa2ab9c0a102406701b80ae24a89e6045401b8478d15005dece6898411003c01e5e4400302c841600e80026ab9a8e0058cea0068066)) (q (ReplayFast.packedGroup 6 0x34289ce3269e8227b8411014c0966c2403f01da2c201880520159d1e2d280ae0738bce00f809901dc06201480567478b462f3803e8768fbe7478b4a02b81ce0058b19015c0568b08056018805211c810e11a803e1e687a63ef808a29c840e715a2562d38b4a0444057014806200f800211a847202b80760b3805672c804901dc0ae11c80162f1807603884a5016caaa0414053000803e01690763138052490405b00f8062000805a04380de3efa2c28768c4e21e848a147808e0639c95037c002016810e00f80622e5887a122851e023818e2ad8bc222a8411016c05a00f907502cc3fa09c408f2c2851e304407702487b9014c05a539844d012df86012403f000805200f94e60378216113924100fc10e014806200088da01d803e02382ce68d8af5023cb0a1008c122efa0f900fc10e014806201d8aba103800229c8c4e23188e602c8c062fe9e0a3539de200f82ce71484a61da83fe008808e1d3844e04689d20b8a0da021408f0438002018805231388da2398bfa01d8c06782803e0b384a60089fd23539de271483fe29c8aba231840e1da864e72e8b4e2c784aa02c81d233a87c20f3a11e182844e08e817a023878e1149a5d023d28249e927616f927d00fc062000805231380b2490a2c22c1803d01dc002018805231388da02c807603982ce2f1808e30441072ad8c11039c0022c283d201b803e142407702c805201880023028036142890e2d09d9228a80de69f803e3459a422af89ce2a780766c240b301480021e98c4e087809f00f924101ddb5a1129a6d014c0760858002043805201d815a037848a23688e680f821a1e9809e10581d22c287da05e87b61568e5e3d980363048d2e2e980b2686990e68580e65f240b36d8a1766d6409f2c28be277e8c9a3048c6e2ad81262438a2a219890901dc0524b1810e018800202c807611aa04e2f188da304809200d9a3625f4077000810e01492c610581d22368c4e239848a7098b0a362817a01d809604b8cfa1e3866a02740b31e9821e1d992c610581d22368c4e239848a7098b0a05e8c122f180761568e663e68096027a0d233e8f81027cad22da8b5e2018b22607409704c98d9014c10e10581d2018800212a8c062fe8c0a02c846a11c81062af821608787a61ed80520429e0a3539de22c793de4f580521ec8096399855e67940973888f9a025809e8438b5e33e9a5d042cc0a00d890e2d09dba1b340536369a6e6d680526c240b30008bfa301810e018810a147848a02c8b963ef410b30284aa10581d231388e61229c26141817a042878e04bdb4a63094926b3410b10581d20b3846e2399c2605e855e3998e5e3e68d9e707810a2b5812e04c8ad220194be898994504cdb625249ad904bcae26b74053014a071049c092250411707ea29d044c2da0e14063018810f3118001027da723f29b59025d8723f298d901ddade12d98dd018c0020188bc6025849a141809e00080622f1849a1418c4e01d9241027c47e2bc80b1025c0020188bc60258b0a1419d62037806200080961418b0a2f1809e04380de00080622f180961418b0a0278116304887a88a84164b18f3e12181ee0598111045c09e037806200080961418b0a2f18036043ddea121806e04383d9044d8861ea98d9027c06200080961418b0a027410f1f38145025c0de11f8095038c02a8054097000809630280de21e88ce236807630080622f181be4179dea69f811e4a38059025c0de11f80de01d8062000850a06f8cea02584aa14480e2866810e0878456685410f03780764438002018851212a81be33a810e06f8cea0f08509038c002025806214484aa037807606f8cea1428766417812e01d810e0388112078878a62141135f797ee0f99815043c0766a39a460f99b0d025c0de01d81be00080622f18095027c3d20089c8901fda7e01ccb9e0444063037807e0008062043809e04c87a61e6821e01c81162d09f85045c08a0e14073018807e000809e04380de04c9dfa1d98cea4b184f657e8c9a045812621b8071049c5f2105812604e9a8e6c39afa6c299722c98ad23ae82c104ec4b604f9a866b99ace04e9ac9049d8a66399886630812662f813b1458f9104cc06e2c283d21e9821e04bcb42175406302795ae0378062490401b01b8019043c07e0278ac6089835902fc3b202140630189a8e01880bd038c7d2639409f8b0809e10680e1042d8e66249cea60940e3037848602780de239807e2369c2600081d253992427ad806205280bf11897ed027c00201fa2c23ef8d2e05380be31380e210587a61e6810e067810a8d292c622c90760278139043d07604c810e076993e651991e04b84b6108410f6399886624810e60941336a39abe6c59926043cbb22be40e301b8b0a0f48c0a2fe810a0c39e0a0388d4e207858d02fc14e8b08fbe34b8766037813204380be41d81e25fe84b61e4413304c9075053c00201f8116000807e5398c4e121414b6a398026c381560f840a360c98da24498e9027c07e01b8002) (ReplayFast.packedGroup 6 0x12f409314d854600180a61809dfa472407b1808836342405723a807a01590d501ec8ea01e408f0c18f126ea407b01590da01580e223486e232e90c2292807a4339c6e33788de22f836e1e5902642c90ca40e89c220f87ea0a2808e42082421a8934d023d0c22928a621bf92c60648d221cd817253a8f4901ec05623490c22928a6203888f6241809223790b201ea02e8548f3622f90ca20f894a34c8f5d01ec8d224188de86290b226990c21b886fe4b1819205c807a40988be1f5808e432409303880560de809240940e301588ea2a140b309e8caa03f407b1eb82460cf9bb682e405723486e201e80563379c6e0db80e202c81074709226515942a4e58a4a87a40e301e805671b836e33788d21b880b203840e722f9389038c0e605a80e247c90ea1a8a066034867d039d1a24df921217789c209086a27c040e367088be4e185ba46b40b323481d201e805671b86fe0648a4e16987960db89c61b892c605980b217788be03899c21cd9439038ca4a486922a02a8d2234d888902cd2ea16da1aa3624057015807a02c88d250a86e203892266708281038e29a284852502cc07a015934a23480ea1b880e24d291c250a939609189aa05a83122c38df25058de63cd96ca24793c602ca1fa0db873e76889d502cc2462c3941667080b1038c8f601e88d21bf91c2515942a4b1a1d634885d237a94160c180b322d9435015c6e202c807a015934a2d881d203785360a7a0fe22f8301037c16a26988de22f80de6709e464e140df87e85e67f2921902cc07a0158b6202c86fe4b188d207481921b888be037943a670922902cc07a0158b6223788d20de87d61bf92c6074819205a934a8a68a3222f80b1037c6fe14d854689c860217e84ae3138b3902cc8f661487ae5018d22124a1d5023d8c633c9fc9015c0b205a934a1b8805609e808e4d29e46458408f05a86e209183127918b0e37c93763798f361ac891e4968cee33c8b9a66140570238056471408f234934a23d80b203a805634888de46587ae0378aa1015c07a1bf92c623481d206480b205a934a1b882460c48df23cd891e33c80561b8934a02c816a091831237c8f362478cf20148cee37986b22c3807a0db808e4738b9a63240b323486e246888de50080d202c40ab05a8dea3c48312844a2f101ec03a02a88d21b8807a71b836203893dd01ec8de00e80aa23486e24f7807a038d20667088be4f9407b234853600188be06780c601e40ab00e80aa46188d24f6816a23793d217480d24d2918626f88d24f68a4a1b8870222f93e22178f0a180a12102ac03a02a9189037c3063c4a2f102cd34a03a82463668cf27a740ab00e88d21b8870612a93fe16793de348816a5b48dea37c8df63c38dca3c688de22f80aa02c81f620fa2f22d6888a21887b230640bf00e918902dc03a4fe40b300e93e502bc03a48140ab4f5941a3599415017ccaa4588e9e017824e662409f46591ae43a92c6879923a45b8dea3389f41026d1f27fb8051025c28a01940934d286e20db90da1319039023c36e4d2808e32a827a03f9375023c2461b886fe4b181660c48dea0729cae482406f0a3806d01ed3ee4f593e614f93dd01dcd221b7406f26a82460b28311019c9aa8d482460b2406300e9099017dfee458867a45b40570ae8166612856265440530a28a460919dca095404732f863d00fc57219740070d88005006ca4267c40072779f6d000c06200f80020018046014801a082880a015401b7168b4a02d81ce51aa12e01b801a7c984a200d840e0828065014dc5a51a80b61e982065af80762d28b4e2aa94e601b94aa24a9f266e580aa0b9844200286963394047018803e00180b6073809d005ca3a7134007018803e000800611a9bce0b3811622ca0a9001c016018803e02d8002014807a0179bce0b39f76820803630c88ba22ca3561a184122aa8ab682c8c1201184aa105803a66999c66799a1a6848aee001405f01e8052018803e02d808e0179f75023c05200f8056000407b014803e0009bce08082cd017e27e81e405300f8002014851e04d820280240530008b0a005806200f80b6014808e1de8036017830e311834202c83fa2ad8079023c052000806200f8b0a00580b61e9879a8d288b23ef9c561048ab62d28c1202fa005014c0620008b0a005803e02d808e00d810e23680523048ab62ef807b83e8411014cb0a2fe83b278280868014017018803e02d8b96014846a005809a278807a07e851901ec002018803e014846a015dbce0b340530258b9600f80021228052043809201e8055014c03e0808051026e35a2b940572e5805277e8c6e018803e02d801602583920158099024d18e2b14053000806200f8b9612280e2024809610580b6074810e23688e608387da1ed805202b80de30489ce2ada35a10440e3141928d037c09202b8c122ad81261b3890d02bc0922e583b21f08109026c05e1c840972e5806200f80b61e980161e683420e1808f00f820e1e940771e681ee1e980460b34057)))) (q (q (q (ReplayFast.packedGroup 6 0x2493c6001944a28f805e1b89f560a5872e38181ca8cd8dee3dc823a48e90d60408a7e50540930148006512809601740530178052025809216aa28e4788712027c9b2026c5424c240930d489b228f809a0249039026ca3e4c29f563818dee48e9075025c6fe1b894f26f29dee8769a3617a85e215c8a0e76d89324d280960569585025c4ae3009076261932d017c6fe4b1805e451408f2369211017c05e1b8805223689b6176932d017c6fe4b1805e409805e470808e28f89b2024ce9648e408f00191bd017c05e41d407b294a179017d6c2014c0064d4401b46582fe4e9400700188d21b888be027960a02688ea006857a477401b006809e337934a00188ea026809658288d21b880528308091014e0c24bb401b026800602580860279dee00688d229a807a23a8096027934a017809a001808677b960a22f86e202391de014902267091a9026c09614e8005023d34a234805e00186e20239135017c00602580860279dee00688d229a86e233a805e01edc6e2718a4e63e80a9017c08677b960a4d28cea09e807a0179e76026407b33a8caa09e81a64378cea091807a0d2998902ac8de050852e1e5830e2aa8ab204a82be05d848a092840683581ad027c702025c01a48c803a4c5405301493c619d92f5024d34a0379081006c01a136407b0ae890602c401b01e80920068b6222f86e223a943667090d5024c07a0068092001960a489401b024801a4d28b6205c84aa00188d21b888de02580aa027837a23a819200188be58281c685f9821027d60a22f88ea29284aa027902502ad34a025960a05c84aa43a837a23a87d606485e6614409702e9325006c01a024c4aa1c1408f3668c6e5899329006c00612a88d271b89c629385a63c18796006407b1dd8005015c2b2876401b0068d562ba816234a8c1212b401b3119e3e12b400723a88d20068092023800650b9c6e4d290da0ca9399001c8ea00690da0249c6e4d2808e00187ae1fe816a042400700186fe02388d20249c6e03a80564d2801a01e921643180964b891a648e82ee37a9ff24ec408f006808e2389419024c01a01e805600188d21b8837e02480aa436837a50b80ae67080e622f91b1039c16a292831e37c8de6670828a77d824203940af05a837a27690ee47d80d281986761a792028d691d102ac0921fe80061e5837e0de801a01e805623486e21bfa35e06492c64d28b323f680aa1eb848e63b824640a90ee670872e04340ab02480060df837a00688d246980964314093001837e023c01a01e86e202b88de48390b667088be502401b1b880aa01580fe71b934a03b80ba023801a27688ea40990820e0824e024909103bc01a23780ed03fc0060df801a41d408f234801a02a80061bf80568d7934a23d88de03b87ae23a88be29290ca4b185ca348808d03bc8ea42c40ab00688d223a90c1006c1d223780561b880ee05a80fe02a9c6e22f934a1eb831a00699c21609fce04293626db9155006c6e203b80fe02a9c6e4d2831a1eb89a222f816a07488de01e8b0e08e824e04290e247b82ea0318019042dc6e015800623486fe2cc9da502ac0fe03b816a07488de015800627688d21b8837a02a99c216096d237d8dca042810e4d28a4e8d7852e14888be459a35a2a391021118acd043d6d237c8f36276862a31b9dfe22f9165042c0aa03b86e25b48df237999c203f80560c6828a4d29df68d782421d640ab001837a01e90ea00187960de80fe03b816a07488de01e805627688d21b880d20c6934a8d7852e14888be5ea97a234d97ae3128d1633480aa47b867647e40ab8bf80a903fc0ee23786e203f99c222f931d03fc8de01e920903bc0ae01580ee71b934a02589a223480fe22f941e46883366db93ad03fc8d201e921103bc006234837a468805602b80ee4d288be8d7807a234941e48487824df40ef001837a23491a2025c07a23486e2034809648440af23788d250040935c686123cb407b00180630db95b1004d23a7539b81001c03a4ff8702004806200188d21b888ea03880ae00e90aa16093a1001c05614d800601e820a024406f4a2868a4e8406300488d2167803a01588ea8d788de018917245f901645d87ae268816a03b9dfa31b9fca01b40ef45c9176405917e26887ae43e80d63c2806f22f9179018e35e23a803a4fb806231b86e2366406323486e277e803a0c9824603880622c39d7a412868a421406300e80624e7816a01b40e300e93dd004c0562768cd23458d0e17a860200482a67aa866211c8a25004c05600488d233489da34385ea31b8d162d58f4600e8a6a79c9d968c78a0628280e2439917e45d9172853862a03b8f2e45e81ca30a898e0a840e33d189da33486e23438c6e00e80a736693ed004c05633489da34385ea29a82ae198801223088de0daa2522818a89004c05633489da343860217a803a2348cd20ab86622768d0e31b8d162d58f4629a9d968c7811e0a881ce22588be0048326407917245d80ee45e40135188012520407b001807a) (ReplayFast.packedGroup 6 0x4b196b21c492424c980d629f8f7a2a59535017c036478403300a934a267805e00c916274e8f7a3798f7637b8f7207282460a29ef287f8315017c03647c803300a800e29e803607487ed00ac03200a934a267935667792f900cc032003a19a41d403300c802a4d2805e0398066039a192003934a1e687120cb8e0a3799146091865633ca09d019d1c21db93c5017e1f60179456091800e1958cf27fe9de500cc00e00a934a00d8032019a19a40e406700d80e648990ea7d291fd00cc02a00d88f100ac08e03c87de03c808e00a934a267803201986ee8328f5631b8dea34281ca2e49f5642493a603388da4eb406700d806642040334d2899e013803231ba0ca42040f3023802a4d280f216487120219dee044824e1bba1928cd41131c483ad03cd34a00a808e29e80f200086ee03ed162017939903cc6e203c944e3d540f345884c64e6408f00a934a0238ff600d8a7a03c80f700492c61d896b103cc00e866899e28f8a7a76582a60139ece31b8b5600492c65ac90b21c49ff683c96aa3de823a3c3a1c673e408f00a934a267808e7b287121d0a19268240eb10c9195036c4324e940bf0e180bd023c02a03687120239056471408f017914500ad34a00a808e1f7808e00d899e03a88f628f8a5a48a903a47c91fe348824e1bb9e7e3b18eca3cd8dfa3d688da2468322215921103ac7fe013837231ba0ca40c408f0349d9600d91f2482903a033808d00ad34a00d80f23329d92482903a3fd88da00a80e903cc00e00d8a7a00492c65ac903a866802a1d89d9648288da03ac5be48440e345b9e3a4d940d300d91f206a90e9024c00e03e837222686c60f48091017c736415403327a837203c972e3b38cd276780320098236249805e10240cf09385bd01be322098403729e80ce00d806d02de332877403700d8cea03380e100dc0ce29e80362cd80b5033c0360d795b102fc00e5718111022d2c6004c0ea0044037451913200d92f901fc24e2678a3e4098fd255491a237b8f7623383aa465406f02580021bb86e5012e26a4e54037022804a29e839600da30e8b0803601b9d4a049406f02f8036091807e02f824600e8a3e13f811601b90a900dca7a00d8a7a00e839646290aa03d80d22439ed605a8f762db811a247a0b63269dfa618850a2259ebe03397cd046ca7a31b9dfa4e89b0214240d329e803a46290aa03d8a3e034a0b63269dfa1429fd64e840d303d8a7a28f803a091806e2338a2901bc0d229f96aa3de8c6e3799dfa01b82c503dca3e29e8f46765890a28a82460348a7e5aa8f7a31b8f0e3798816342404b012808a038ca7a8b0404b012808a03d8cca23680e20469d46049c03a4fb411b332824616f9d92045c03a4f540f7012808a29e803a03da0b63268f4677e850a236890e2398a2a00593a103dca7a09188da24385be2398a2901fcc6e5aa404b00e808a46240230ec800e5778b9609894d603d8ab6333807e01280220e7411300492c5043cc06569408b02280d9042df0e8064103003972103fc00e79340471a3804503bca4e2a340eb00384d9039c00e71540df00187a5036c00e1e640b33318a0102bc00e18640ab003860d029c00e1c240970038701024dd6a166405f3338231014c00e579401b003a27d004c6f2000400f0019352006935e35a80524c5801a02480961bf92c6003805e09b934a28d91e24c2801241d4097003801a02480670dc87fe1d8a28d014c0520068091014c0524b186fe4c5405300384aa1c1835e56f8065003cd6a003914635893561b8805277e8d0a2e48a3e4c292427139325024c0063ef400f31d800e4b186fe46280923d193ed024c6e216b98d100ac24643a400f3d1934a00386e247884c6451400f12a8cd20ab87061cf8f2219985ea178a23277e8d0a073802a003849631384ad017c05e1ff406712a80660248b962e494b28af82d612a8f8a72284c100fccda00f409369f8d0a180974d019c9ea7dc950a0ba405f1e5804e17a85c1014cc6e3268d9a4d2401b00e805e0068051017c0ae006cff6006405765d9b222449b29006c0a6025805e0068a1a1d085ea015401b025805e01980a6001809246f80920178cca7649d4a4d280061b892ae0069221024d1460178cca7649d4a4d286e2024801a02a40671d19ec9006c28a00680da01940ab0bf926d024c6e247f91ce0a3868a024409702580061b880b202a93f24608a1a3d18c6e36693e902ac0b202980961b8870602a93fa3d180dd02ac00646190fa2869ea602a85fe340838a65740df74e8f7637b98d24c440bb305893d02cc0064fd918a02b80a61b8806e4e8828e75280924fb40a702c80a601780ba1d08ce23428d1617a9ef902ec0a62e5805d02cc0a61bf805e4b18b9677e8c8a32585fe76da2567b2882a3148ab61e58c1221e8f89029c0ae4629d4a77e8c6e1b880a502bd3fa025c03a02540ab25ea3565ed87e66c9a16e060409733a80524c540930959dc6634407b09a8079014c6fe4b1805e01480920d49225024c052)) (q (ReplayFast.packedGroup 6 0xf79ec5013c04e001879a1e987120db90ea47f9226090828e1df404f001a19201f879a1c4832e3828de6020824201393020fb8079020d16e3a991c101fd026185909101ed42a2329415012c04a004407783784a61b6406b02b80aa143864a191864201a9d5101cc3b200188d223781a23139c3d00bccca8068b9e7c34027009802e3328072806406700a8cca76b405f0149aee042404b001930500ad24200d8012001837a0db804a1e6871200a934a2349146017903a48485d219f405f09180067a4865667b8e0631b8cf237ba0124359e3650a402b001879a29a88fa2718a4e23488de22f870e1da802a109404b00480061e6871200d836e0de85a20018a6a23e89c623788d27d4811e03b802a5fa403f00d80120de914500dc0de004c0124d440332ab83b60434017001801500acc4e06840171cf82f1004c0364788012005805e4c28ea64be4017004803221f801626c8d624e6942e1bb802a02d90d900ac01228f801635889b2012802a3a58065005c01221f801600c8a7a50a939651586ee1cd803e3cf96d237a8dee0728f760cb8946877403f00580124e5804a00a8a3e0ef83725059e3226b823a2889dd9004ca7a00f80124b196b21c4809e0128a7a00492c65ac8712003a19a00f801600c8a3e50a93c6435829610ca0f250598ba27c403f012802a0058a7a00f8fbd012c01600c8a3e01d804a21f807a08b91c24e59a5a4f1407b28f8f723dd81ca37b9f56038404b00d804a87d86ee0a2997e1a8810501dc07e864807626c800e01e407f01d8d6226c800e03991c60a2807b1e68712682407700591c226d828a01d93c61cb9a0901dc016470828a26d80e601e9455017c01600c942a4f193961cb9f560a586ee10c8e065058dee5b488e6435403f09a89d27aa82a623e8a72338874216c9bba00f9d2e10283f63df80ae3278091005c02a0059d4a0219dee017856e034405f00a801615b801600a9d4a1648712418401700a803229e805e005807e09b808a01d942e4e693ca1bb872e7d58296381843237b941a5b488e6436407700a89ce8c884aa02c8736348808e1bb808226480762e488ba2398c524ed80ba42440774eb8d221cd8a3e036894625389560a49dda3dc8f760728ebe3ffa24637b833201d8d3a5b481b1023d36626482961ce843230593762e48c5101fc016017807e023939a47186164f2408f8648a3e1cd832e3818dee78580e279f83ad01fc05e00d8a7a03d4017017802a273803200d8a7a484922a47f8d221cc8cc2005826e15280b28c8808a47c89921bb9e7e1598ec23b18c163c38ea23148b562e48b9648291ce19c9e1e18c9af210b8811005c03647f802a43a80d23269dfa34291ce2e48016482405f00a89ce00c8a7a3d180b202280be01f805e4e686ee0009d96023405f00c8a7a00a8f4602280be01f89ce3348d162d580b21cd8d22765a35a1ff8372030809a1bb805e000409b28f93760269259030c37200a8f4628f8a7a42c908226b86ee77680023dc87963afa362170409b26b8a7e0359a0a2a58f7901fc4aa00a8f46765809a030807e4e640c328f8736030828a22484324dd40c328f80c2348873645880ea1bb894625389560a49dda3dc81ca3af8ffe891833201d81b234e40c34df889246840bf00a80b23d189ce00d8a7a47c9d961bb800244c90ea023c7fe0dc805f1e580ce60a85c1013c28a20c4033017804e00c808e0219dee4be93563a99309023d34200cc04e00a808e15b8031023ca7a01388ce00a89ce017808e074809a09980b24be86ee00080ce4c28a3e7d580820728d223dc8a7e506409b03e86ee29e8036074838628f87a21c4a24a451407b1cd9a09013c05e0238a7a00d802a074809a29488fa00492c60028c0a4d589b235880be274807a24c826a24b96b23239d361c4804e0309db688a887268293360a185f5030c5424f2404f02f802a0238a7a00d81d20269356358804e4d7409b294809a8ba87e1024ca721d08ce255c85b27aa9bba2d38c361fd408f00a80360238092236903a42080c20219dee15b90923a990d5030c8da023802a29e809242086ee000803640e826627488fa3cf90da34880b202090920a99ece334a35a1ff905e89d879603082a9033c2a63349dfe8d687fe1e585c20aa9cde6e582f5024c02a02389d201e826a0249075023ca3e02380be2369026420889218590da21f909102fc03629e88da02f409b5f08f46326a20677e80fe02c825e161408f00d88da40e40670dc9bca78c863a4e6404f16c89d223e95722d3807a7f640335f08a521f189ce06da096777402b4d2803200a899e8328c724d5402b019934a00c824e28f802a5548dea0729f564c2402b00a80324d2899e189804d01fd132471402b00c802a074934a44c807d019d34a00c824e00a899e00d8a3e5548fd237b92123dd8a7e233920900cd2fa00c805e29e80124b196b21c4934a267809900cca7a00c87425ac808900cd342017803200a934a28f8a7a27a9ece2d5a35a7658012) (ReplayFast.packedGroup 4 0x66803101cc066133406f234a31901ac9f600240670088095002c00a4b1405b12a8059018c4aa52a405f12a95c9015c4aa3c1405312aa24d013c4aa699404b12aa0bd011c4aa57e403f12a83d100cc4aa125402f12a8c1100ac02a13884b25e6402b5e784ca5fd4027009802a13884e663d9902244983500ac05613e97d1009d70e02884ea6649b5e2449b75008c0a6002c012002801b0df80dd005cfe633b8a75002c02a00280228c78022002802a0068015008c00a005802a00c8022037836e5ac87620ec9d4a00981026bb802d008c032002802a008801500cc03e002c016002802a004804a01196b200c88fa2718a4e01c88de22f9bd21da97d500cc00e00c83b201a88d20149e2201d404b011801200a80160ec829a237805e2718a4e01c801e6f4a019011c0160118011006deda006402357180220e140470de95c5006d5c6006838500fc01600a89ea01b401700a80120018016037836e1e6803e8c7876100fc01201980174be801201180164788012001907600f82420a2879a1c49e924c08e0a37988d20fb9429011c04a004802a01391624d99396420804601891f1011c9c21a39f561cb99ee3829f024d28de63a8823a81882d20118e6e4dd80c6))) (q (q (ReplayFast.packedGroup 3 0x102805600a988212c988500ac00a00592422d4843600a40575e6987e10d9241014cb0a011c04200980660b340430328009009c00a01980561e9400700180dd005d88e62884b2630400733a8026001837e234800a8c6837a2378c4e03282ce709805e4d2801631b804601a807604840170148016138804101dcd9a272406b8c6804213884ca272824665b404301098a212c988d010c07633e803312c98b1009c0060df88d2002a31a13380260108c51009c37a0df88d2002a31a00184f20e9805e4d284ce01a9e22009a0de00c407733e9899014c5ce6d08cee6d3404f0138052) (ReplayFast.packedGroup 2 0x1c4e213e96cd000c03600080060df8011001c5ca002400300280520008bba00b400300880021bc8009000c026010800a00384160118766639800229e800631388de0059c266368ad26f78f9e3da8d71005d89a00c98dd003c052002804600f804a003805a0188042009800a005801e)) (q (ReplayFast.packedGroup 1 0x6801200380022348011000c002004800a01c800629a804e2a08035001c066001400f01b8009001c00653794f613994cd001c00608a96b5) (ReplayFast.packedGroup 0 0x3a4c58012)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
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
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2193:=zu 41 1 [43,45,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2333:=zu 45 0 [44,47,13] (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  intro h16 h23 h62 h64 h78 h87 h88 h92 h93 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u17 := (R (R (R (R (zp true [22,61] [16] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126)
  have u81 := (R (R (R (R (zp true [22,61] [16] 1 0 (by decide)) u23 23) u62 62) u87 87) u126 126)
  have u33 := (R (R (R (R (zp true [22,61] [32] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126)
  have u97 := (R (R (R (R (zp true [22,61] [32] 0 1 (by decide)) u23 23) u62 62) u87 87) u126 126)
  have u14 := (R (R (R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u23 23) u62 62) u78 78) u87 87) u126 126)
  have u29 := (R (R (R (R (R (zp true [22,28,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u93 93) u126 126)
  have u13 := (R u45 (R u29 (R u14 (zu 12 0 [13,28,44] (by decide)) 14) 29) 45)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26849 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 6 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R (R Z983 u81 81) u87 87),(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1852,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z1852,Z1852⟩,(R u120 (zu 53 1 [55,49,37] (by decide)) 120)⟩,⟨⟨Z185,(zp true [11,19,38] [] 0 0 (by decide)),Z185,Z185⟩,⟨Z1127,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1127,Z1127⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,53,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨(R u104 Z383 104),(zp true [14,26,62] [] 0 0 (by decide)),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1352,(zp false [17,29] [46] 0 1 (by decide)),Z1352,Z1352⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 14 0 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [22,26,37] [] 0 0 (by decide)) u23 23) u87 87),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [7,19,25] [] 0 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1000,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1000,Z1000⟩,⟨bk109.1.1.2.2.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120)⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u23 23) u87 87),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1215,(zp false [6,54] [46] 0 1 (by decide)),Z1215,Z1215⟩,⟨bk43.2.1.1.1.1,(zp false [6,29,53] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨(R u14 Z471 14),(R (R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1397,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z1397,Z1397⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 18 5 (by decide))⟩,⟨⟨Z758,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u23 23) u87 87),Z758,Z758⟩,⟨Z1605,(zp false [29,53] [46] 0 1 (by decide)),Z1605,Z1605⟩,⟨bk113.2.1.1.2.1,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1038 u88 88),(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1994,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),Z1994,Z1994⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨Z285,(zp true [11,31,47] [] 0 0 (by decide)),Z285,Z285⟩,⟨(R (R Z1305 u81 81) u93 93),(zp false [9,51] [40] 1 0 (by decide)),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(m.conC 2 (by decide))⟩,⟨⟨(R Z511 u78 78),(zp true [19,31,47] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1419,(zp false [20,29] [46] 0 1 (by decide)),Z1419,Z1419⟩,⟨(R u104 Z2476 104),(zp false [17,51,57] [] 0 0 (by decide)),(R u104 Z2476 104),(R u104 Z2476 104)⟩,(zb 24 3 (by decide))⟩,⟨⟨(R Z824 u78 78),(zp true [25,38,41] [] 0 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1636,(zp false [53,54] [40] 1 0 (by decide)),Z1636,Z1636⟩,(R u120 (zu 51 1 [49,55,59] (by decide)) 120),(zb 47 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1101,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1101,Z1101⟩,⟨(R u104 Z2084 104),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R u104 Z2084 104),(R u104 Z2084 104)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R Z349 u87 87),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1322,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),Z1322,Z1322⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 7 0 (by decide))⟩,⟨⟨Z579,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u23 23) u87 87),Z579,Z579⟩,⟨Z1439,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z1439,Z1439⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(zb 28 1 (by decide))⟩,⟨⟨Z926,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z926,Z926⟩,⟨Z1768,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z1768,Z1768⟩,bk113.2.2.1.1.2.1,(zb 54 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [7,11,21] [] 0 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R (R Z988 u81 81) u87 87),(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R Z1862 u40 40),(zp false [3,29,33] [] 0 0 (by decide)),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨Z189,(R (R (zp true [11,21,22] [] 0 0 (by decide)) u23 23) u87 87),Z189,Z189⟩,⟨Z1131,(zp false [6,20] [40] 1 0 (by decide)),Z1131,Z1131⟩,⟨Z2175,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),Z2175,Z2175⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z390,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z390,Z390⟩,⟨(R Z1356 u92 92),(zp false [17,51] [40] 1 0 (by decide)),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk109.1.2.2.1.2,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 14 4 (by decide))⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R (zp true [22,31,41] [] 0 0 (by decide)) u23 23) u87 87),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1572,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),Z1572,Z1572⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [7,19,41] [] 0 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1004,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1004,Z1004⟩,⟨Z1943,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z1943,Z1943⟩,(R (R u120 (R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,25,35] [] 0 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R (R Z1224 u23 23) u56 56),(zp false [9,17] [46] 0 1 (by decide)),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨Z483,(zp true [19,25,41] [] 0 0 (by decide)),Z483,Z483⟩,⟨Z1404,(zp false [18,30] [40] 1 0 (by decide)),Z1404,Z1404⟩,⟨bk109.2.1.2.2.1,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 20 3 (by decide))⟩,⟨⟨Z775,(R (R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),Z775,Z775⟩,⟨(R (R Z1620 u87 87) u93 93),(zp false [30,53] [40] 1 0 (by decide)),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨Z2626,(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),Z2626,Z2626⟩,(zb 42 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R (R Z1065 u17 17) u23 23),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨(R Z2020 u40 40),(zp false [5,20,29] [] 0 0 (by decide)),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨(R Z297 u78 78),(zp true [11,35,47] [] 0 0 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1309,(zp false [9,54] [40] 1 0 (by decide)),Z1309,Z1309⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,29,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(m.conC 5 (by decide))⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [19,35,59] [] 0 0 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1424,(zp false [20,51] [40] 1 0 (by decide)),Z1424,Z1424⟩,⟨bk49.1.1.1.2.1,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 25 4 (by decide))⟩,⟨⟨Z828,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z828,Z828⟩,⟨(R Z1646 u16 16),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u120 (zu 51 1 [55,59,35] (by decide)) 120),(zb 51 0 (by decide))⟩⟩,⟨⟨⟨Z159,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z159,Z159⟩,⟨Z1105,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z1105,Z1105⟩,⟨(R u120 (R u104 Z2089 104) 120),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z353,(zp true [14,19,62] [] 0 0 (by decide)),Z353,Z353⟩,⟨Z1326,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1326,Z1326⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 9 0 (by decide))⟩,⟨⟨(R Z590 u16 16),(zp true [21,26,59] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1477 29),(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R Z932 u81 81),(zp true [31,35,59] [] 0 0 (by decide)),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1778 u97 97),(zp false [3,17,18] [] 0 0 (by decide)),(R Z1778 u97 97),(R Z1778 u97 97)⟩,bk113.2.2.1.2.2.1,(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [7,11,59] [] 0 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z992,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z992,Z992⟩,⟨(R u104 Z1874 104),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u104 Z1874 104),(R u104 Z1874 104)⟩,(R (R (zl 54 0 [55,52,50,38,22] (by decide)) u23 23) u56 56)⟩,⟨⟨Z193,(zp true [11,21,41] [] 0 0 (by decide)),Z193,Z193⟩,⟨Z1141,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z1141,Z1141⟩,⟨Z2193,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2193,Z2193⟩,(R u45 (R u29 (zu 60 0 [62,44,28] (by decide)) 29) 45)⟩,⟨⟨(R Z400 u88 88),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1362,(zp false [17,54] [40] 1 0 (by decide)),Z1362,Z1362⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 17 2 (by decide))⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R (zp true [22,35,59] [] 0 0 (by decide)) u23 23) u87 87),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1578,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),Z1578,Z1578⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [7,19,62] [] 0 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1008,(zp false [3,5] [40] 1 0 (by decide)),Z1008,Z1008⟩,⟨(R Z1967 u40 40),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R Z1967 u40 40),(R Z1967 u40 40)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R u14 Z256 14),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1254,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z1254,Z1254⟩,⟨bk107.1.2.2.2.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨Z499,(zp true [19,26,35] [] 0 0 (by decide)),Z499,Z499⟩,⟨(R Z1410 u92 92),(zp false [18,53] [40] 1 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 23 1 (by decide))⟩,⟨⟨Z810,(zp true [25,26,38] [] 0 0 (by decide)),Z810,Z810⟩,⟨(R (R Z1624 u87 87) u93 93),(zp false [33,53] [40] 1 0 (by decide)),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R Z2651 u56 56),(zp false [29,33,54] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [7,31,47] [] 0 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R (R Z1093 u81 81) u93 93),(zp false [3,33] [40] 1 0 (by decide)),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R u104 Z2032 104),(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨Z307,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z307,Z307⟩,⟨Z1313,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Z1313,Z1313⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 3 4 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1429,(zp false [20,57] [46] 0 1 (by decide)),Z1429,Z1429⟩,⟨bk49.1.1.2.2.2.2,(zp false [18,29,30] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 26 2 (by decide))⟩,⟨⟨(R Z905 u17 17),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,(zl 51 1 [50,49,59,35,19] (by decide)),(zb 51 4 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [11,14,25] [] 0 0 (by decide)),Z164,Z164⟩,⟨Z1109,(zp false [5,29] [46] 0 0 (by decide)),Z1109,Z1109⟩,⟨(R u104 Z2093 104),(zp false [5,29,53] [] 0 0 (by decide)),(R u104 Z2093 104),(R u104 Z2093 104)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z365,(R (R (R (R (zp true [14,22,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),Z365,Z365⟩,⟨Z1338,(zp false [17,20] [40] 1 0 (by decide)),Z1338,Z1338⟩,⟨bk107.2.1.1.2.2.2,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 11 1 (by decide))⟩,⟨⟨Z606,(zp true [21,37,62] [] 0 0 (by decide)),Z606,Z606⟩,⟨Z1519,(zp false [24,29] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨bk49.1.2.2.1.2.1,(zp false [20,29,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 31 3 (by decide))⟩,⟨⟨(R (R Z957 u17 17) u23 23),(zp true [31,38,59] [] 0 0 (by decide)),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨(R Z1782 u97 97),(zp false [3,17,51] [] 0 0 (by decide)),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(m.sepC 53 (by decide)),(zb 57 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [7,14,25] [] 0 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z996,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z996,Z996⟩,⟨(R u104 Z1880 104),(zp false [5,9,29] [] 0 0 (by decide)),(R u104 Z1880 104),(R u104 Z1880 104)⟩,(R u120 (zu 54 1 [55,62,38] (by decide)) 120)⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [11,22,35] [] 0 0 (by decide)) u23 23) u87 87),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1145 u88 88),(zp false [6,51] [40] 1 0 (by decide)),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2204,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z2204,Z2204⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u23 23) u87 87),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1381,(zp false [18,20] [40] 1 0 (by decide)),Z1381,Z1381⟩,⟨Z2329,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z2329,Z2329⟩,(zb 18 0 (by decide))⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R (zp true [22,37,62] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1585 29),(zp false [29,33] [40] 1 0 (by decide)),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u23 23) u87 87),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1025,(zp false [3,17] [40] 1 0 (by decide)),Z1025,Z1025⟩,⟨(R u104 Z1982 104),(zp false [5,17,29] [] 0 0 (by decide)),(R u104 Z1982 104),(R u104 Z1982 104)⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R u14 Z267 14),(zp true [11,31,35] [] 0 0 (by decide)),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1284,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),Z1284,Z1284⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u64 (R (R (zl 63 0 [61,59,55,47,31] (by decide)) u56 56) u62 62) 64)⟩,⟨⟨(R Z506 u78 78),(zp true [19,26,62] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1415,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z1415,Z1415⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,29,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 23 5 (by decide))⟩,⟨⟨Z820,(zp true [25,35,41] [] 0 0 (by decide)),Z820,Z820⟩,⟨(R u64 Z1629 64),(zp false [51,53] [40] 1 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u120 Z2659 120),(zp false [29,53,54] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1097,(zp false [3,53] [46] 0 1 (by decide)),Z1097,Z1097⟩,⟨(R u120 (R u104 Z2078 104) 120),(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R Z323 u23 23),(zp true [11,38,62] [] 0 0 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1318,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),Z1318,Z1318⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 5 4 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1433,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),Z1433,Z1433⟩,⟨bk113.1.1.1.2.2.2,(zp false [18,29,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 27 2 (by decide))⟩,⟨⟨Z920,(zp true [26,37,62] [] 0 0 (by decide)),Z920,Z920⟩,⟨Z1743,(zp false [3,6,29] [] 0 0 (by decide)),Z1743,Z1743⟩,bk49.2.2.1.2.1,(zb 53 2 (by decide))⟩⟩,⟨⟨⟨Z172,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u23 23) u87 87),Z172,Z172⟩,⟨Z1113,(zp false [5,51] [46] 0 1 (by decide)),Z1113,Z1113⟩,⟨Z2102,(zp false [5,30,53] [] 0 0 (by decide)),Z2102,Z2102⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1342,(zp false [17,24] [46] 0 1 (by decide)),Z1342,Z1342⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 13 2 (by decide))⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [22,25,41] [] 0 0 (by decide)) u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u29 (R u14 Z1527 14) 29),(zp false [24,53] [40] 1 0 (by decide)),(R u29 (R u14 Z1527 14) 29),(R u29 (R u14 Z1527 14) 29)⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 33 1 (by decide))⟩,⟨⟨(R (R Z962 u17 17) u23 23),(zp true [31,47,59] [] 0 0 (by decide)),(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,18,51] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(R (R (zl 53 0 [52,55,61,37,21] (by decide)) u56 56) u62 62),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 62 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R (R Z984 u81 81) u87 87),(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1853,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z1853,Z1853⟩,(R u120 (zu 53 1 [55,49,21] (by decide)) 120)⟩,⟨⟨Z186,(zp true [11,19,41] [] 0 0 (by decide)),Z186,Z186⟩,⟨Z1128,(zp false [6,17] [40] 1 0 (by decide)),Z1128,Z1128⟩,⟨Z2155,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨Z384,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z384,Z384⟩,⟨Z1353,(zp false [17,30] [40] 1 0 (by decide)),Z1353,Z1353⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 14 1 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [22,26,41] [] 0 0 (by decide)) u23 23) u87 87),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨bk113.1.2.2.2.1,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [7,19,26] [] 0 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1001,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1001,Z1001⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R u120 (R u104 (zu 55 1 [54,53,39] (by decide)) 104) 120)⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1218,(zp false [6,57] [40] 1 0 (by decide)),Z1218,Z1218⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,29,54] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R u14 Z472 14),(R (R (zp true [19,22,62] [] 0 0 (by decide)) u23 23) u87 87),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1398,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1398,Z1398⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(zb 20 0 (by decide))⟩,⟨⟨Z764,(R (R (zp true [22,41,59] [] 0 0 (by decide)) u23 23) u87 87),Z764,Z764⟩,⟨Z1608,(zp false [29,54] [40] 1 0 (by decide)),Z1608,Z1608⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [7,26,31] [] 0 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1996,(zp false [5,18,29] [] 0 0 (by decide)),Z1996,Z1996⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨(R Z294 u78 78),(zp true [11,31,59] [] 0 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1306 u81 81) u93 93),(zp false [9,51] [46] 0 1 (by decide)),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zb 0 3 (by decide))⟩,⟨⟨Z512,(zp true [19,31,59] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1420,(zp false [20,30] [40] 1 0 (by decide)),Z1420,Z1420⟩,⟨(R u104 Z2479 104),(zp false [18,20,29] [] 0 0 (by decide)),(R u104 Z2479 104),(R u104 Z2479 104)⟩,(zb 24 4 (by decide))⟩,⟨⟨(R Z825 u78 78),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u64 Z1638 64),(zp false [53,57] [40] 1 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R u120 (zu 51 1 [49,55,19] (by decide)) 120),(zb 48 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [7,37,62] [] 0 0 (by decide)),Z141,Z141⟩,⟨Z1102,(zp false [5,17] [46] 0 1 (by decide)),Z1102,Z1102⟩,⟨(R u120 (R u104 Z2085 104) 120),(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R Z350 u87 87),(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1323,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1323,Z1323⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 7 1 (by decide))⟩,⟨⟨(R Z586 u16 16),(R (R (R (R (zp true [21,22,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1467 29),(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨Z2522,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z2522,Z2522⟩,(zb 28 2 (by decide))⟩,⟨⟨Z927,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z927,Z927⟩,⟨Z1771,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1771,Z1771⟩,bk113.2.2.1.1.1,(zb 54 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zp true [7,11,31] [] 0 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z989,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z989,Z989⟩,⟨(R Z1863 u40 40),(zp false [3,29,51] [] 0 0 (by decide)),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z190,(zp true [11,21,25] [] 0 0 (by decide)),Z190,Z190⟩,⟨Z1138,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z1138,Z1138⟩,⟨Z2176,(zp false [6,17,29] [] 0 0 (by decide)),Z2176,Z2176⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R u104 Z392 104),(zp true [14,37,62] [] 0 0 (by decide)),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1357 u92 92),(zp false [17,51] [46] 0 1 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 14 5 (by decide))⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1573 29),(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨bk113.1.2.1.2.1,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [7,19,47] [] 0 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1005,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1005,Z1005⟩,⟨Z1950,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z1950,Z1950⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z244,(zp true [11,25,38] [] 0 0 (by decide)),Z244,Z244⟩,⟨(R (R Z1225 u23 23) u56 56),(zp false [9,18] [40] 1 0 (by decide)),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z488,(zp true [19,25,59] [] 0 0 (by decide)),Z488,Z488⟩,⟨(R Z1407 u92 92),(zp false [18,30] [46] 0 1 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,(zb 20 4 (by decide))⟩,⟨⟨Z776,(R (R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),Z776,Z776⟩,⟨(R Z1621 u93 93),(zp false [30,53] [46] 0 1 (by decide)),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2628,(zp false [29,30,53] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 42 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [7,26,62] [] 0 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(zp false [3,29] [40] 1 0 (by decide)),(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨(R Z2021 u40 40),(zp false [5,20,30] [] 0 0 (by decide)),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨(R Z298 u78 78),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1310,(zp false [9,57] [40] 1 0 (by decide)),Z1310,Z1310⟩,⟨(R u107 Z2241 107),(zp false [9,29,57] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 3 0 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1425,(zp false [20,53] [40] 1 0 (by decide)),Z1425,Z1425⟩,⟨bk49.1.1.1.2.2.1,(zp false [18,24,29] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 25 5 (by decide))⟩,⟨⟨(R Z829 u78 78),(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1654,(zp false [3,5,17] [] 0 0 (by decide)),Z1654,Z1654⟩,(R u120 (zu 51 1 [55,59,19] (by decide)) 120),(zb 51 1 (by decide))⟩⟩,⟨⟨⟨Z160,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z160,Z160⟩,⟨Z1106,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1106,Z1106⟩,⟨(R u104 Z2090 104),(zp false [5,29,30] [] 0 0 (by decide)),(R u104 Z2090 104),(R u104 Z2090 104)⟩,bk107.2.2.2.1.1⟩,⟨⟨Z354,(R (R (zp true [14,21,22] [] 0 0 (by decide)) u23 23) u87 87),Z354,Z354⟩,⟨Z1327,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),Z1327,Z1327⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 9 2 (by decide))⟩,⟨⟨(R Z591 u16 16),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1484 29),(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨bk49.1.2.1.2.1,(zp false [20,29,30] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 31 0 (by decide))⟩,⟨⟨(R Z933 u81 81),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1779 u97 97),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R Z1779 u97 97),(R Z1779 u97 97)⟩,bk113.2.1.2.2.2.2,(zb 57 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z993,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z993,Z993⟩,⟨(R u104 Z1875 104),(zp false [5,6,29] [] 0 0 (by decide)),(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R u120 (zu 54 1 [55,52,62] (by decide)) 120)⟩,⟨⟨Z194,(zp true [11,21,59] [] 0 0 (by decide)),Z194,Z194⟩,⟨(R Z1142 u88 88),(zp false [6,29] [40] 1 0 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2201,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z2201,Z2201⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk1.2.2.2.2.2.1,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1364,(zp false [17,54] [46] 0 1 (by decide)),Z1364,Z1364⟩,⟨bk109.1.2.1.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 17 3 (by decide))⟩,⟨⟨Z724,(R (R (R (R (zp true [22,35,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),Z724,Z724⟩,⟨Z1579,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),Z1579,Z1579⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u23 23) u87 87),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1009,(zp false [3,5] [46] 0 1 (by decide)),Z1009,Z1009⟩,⟨(R Z1969 u40 40),(zp false [5,17,20] [] 0 0 (by decide)),(R Z1969 u40 40),(R Z1969 u40 40)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R u14 Z261 14),(zp true [11,26,38] [] 0 0 (by decide)),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1255 29),(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,17,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨Z500,(zp true [19,26,37] [] 0 0 (by decide)),Z500,Z500⟩,⟨(R Z1411 u92 92),(zp false [18,54] [40] 1 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 23 2 (by decide))⟩,⟨⟨Z811,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z811,Z811⟩,⟨Z1625,(zp false [33,53] [46] 0 1 (by decide)),Z1625,Z1625⟩,⟨Z2652,(zp false [29,51,53] [] 0 0 (by decide)),Z2652,Z2652⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [7,31,59] [] 0 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(zp false [3,51] [40] 1 0 (by decide)),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z2041,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),Z2041,Z2041⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨Z309,(zp true [11,37,62] [] 0 0 (by decide)),Z309,Z309⟩,⟨Z1315,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1315,Z1315⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 3 5 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [19,41,59] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1430,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),Z1430,Z1430⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(zp false [18,29,33] [] 0 0 (by decide)),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(zb 26 4 (by decide))⟩,⟨⟨(R Z906 u17 17),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(zp false [3,5,29] [] 0 0 (by decide)),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,(m.sepC 52 (by decide)),(zb 51 5 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [11,14,31] [] 0 0 (by decide)),Z165,Z165⟩,⟨Z1110,(zp false [5,29] [46] 0 1 (by decide)),Z1110,Z1110⟩,⟨(R u120 (R u104 Z2094 104) 120),(zp false [5,29,54] [] 0 0 (by decide)),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z374 u16 16),(R (R (zp true [14,22,62] [] 0 0 (by decide)) u23 23) u87 87),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1339,(zp false [17,20] [46] 0 1 (by decide)),Z1339,Z1339⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 11 2 (by decide))⟩,⟨⟨Z609,(zp true [21,41,59] [] 0 0 (by decide)),Z609,Z609⟩,⟨(R u29 Z1520 29),(zp false [24,30] [40] 1 0 (by decide)),(R u29 Z1520 29),(R u29 Z1520 29)⟩,⟨bk49.1.2.2.2.2.2,(zp false [20,29,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 31 4 (by decide))⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1784,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z1784,Z1784⟩,(R (R (zl 53 0 [52,55,49,61,37] (by decide)) u56 56) u62 62),(zb 57 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(zp true [7,14,37] [] 0 0 (by decide)),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z997,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z997,Z997⟩,⟨(R u104 Z1882 104),(zp false [5,9,53] [] 0 0 (by decide)),(R u104 Z1882 104),(R u104 Z1882 104)⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [11,22,37] [] 0 0 (by decide)) u23 23) u87 87),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1147 u88 88),(zp false [6,51] [46] 0 1 (by decide)),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2205,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),Z2205,Z2205⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u23 23) u87 87),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1382,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),Z1382,Z1382⟩,⟨bk45.2.2.1.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 18 1 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [22,38,59] [] 0 0 (by decide)) u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u29 Z1588 29),(zp false [29,51] [40] 1 0 (by decide)),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨bk113.2.1.2.2.1,(zp false [24,29,30] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1031,(zp false [3,17] [46] 0 1 (by decide)),Z1031,Z1031⟩,⟨(R u104 Z1984 104),(zp false [5,17,30] [] 0 0 (by decide)),(R u104 Z1984 104),(R u104 Z1984 104)⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u62 62)⟩,⟨⟨Z270,(zp true [11,31,37] [] 0 0 (by decide)),Z270,Z270⟩,⟨(R (R Z1301 u81 81) u93 93),(zp false [9,29] [40] 1 0 (by decide)),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zb 0 0 (by decide))⟩,⟨⟨(R Z507 u78 78),(zp true [19,31,35] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1416,(zp false [20,24] [40] 1 0 (by decide)),Z1416,Z1416⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,29,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 24 0 (by decide))⟩,⟨⟨Z821,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z821,Z821⟩,⟨Z1630,(zp false [51,53] [46] 0 1 (by decide)),Z1630,Z1630⟩,⟨(R u120 Z2661 120),(zp false [29,53,57] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [7,35,62] [] 0 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1098,(zp false [3,54] [40] 1 0 (by decide)),Z1098,Z1098⟩,⟨(R u104 Z2080 104),(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨Z328,(zp true [11,41,59] [] 0 0 (by decide)),Z328,Z328⟩,⟨Z1319,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1319,Z1319⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 5 5 (by decide))⟩,⟨⟨Z559,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z559,Z559⟩,⟨Z1434,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z1434,Z1434⟩,⟨bk113.1.1.2.1.2.2,(zp false [18,29,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 27 3 (by decide))⟩,⟨⟨Z922,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z922,Z922⟩,⟨(R Z1754 u33 33),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R Z1754 u33 33),(R Z1754 u33 33)⟩,bk49.2.1.2.2.1,(zb 53 4 (by decide))⟩⟩,⟨⟨⟨Z177,(zp true [11,19,25] [] 0 0 (by decide)),Z177,Z177⟩,⟨Z1114,(zp false [5,53] [40] 1 0 (by decide)),Z1114,Z1114⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,33,53] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R (R Z379 u16 16) u40 40),(zp true [14,25,62] [] 0 0 (by decide)),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1343,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1343,Z1343⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 13 3 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [22,25,59] [] 0 0 (by decide)) u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u14 Z1531 14),(zp false [24,54] [40] 1 0 (by decide)),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 33 2 (by decide))⟩,⟨⟨Z970,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z970,Z970⟩,⟨(R Z1833 u97 97),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R (R (zl 53 0 [55,49,61,37,21] (by decide)) u56 56) u62 62),(m.conC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 62 4 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R (R Z985 u81 81) u87 87),(zp true [35,38,62] [] 0 0 (by decide)),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R Z1858 u40 40),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u120 (zu 53 1 [55,37,21] (by decide)) 120)⟩,⟨⟨Z187,(zp true [11,19,59] [] 0 0 (by decide)),Z187,Z187⟩,⟨Z1129,(zp false [6,17] [46] 0 1 (by decide)),Z1129,Z1129⟩,⟨Z2172,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z2172,Z2172⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R u104 Z386 104),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1354 u92 92),(zp false [17,30] [46] 0 1 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 14 2 (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [7,19,31] [] 0 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1002,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1002,Z1002⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R u120 (R u104 (zu 55 1 [54,51,39] (by decide)) 104) 120)⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u23 23) u87 87),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1222 u23 23),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨Z475,(zp true [19,25,35] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1399,(zp false [18,29] [40] 1 0 (by decide)),Z1399,Z1399⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(zb 20 1 (by decide))⟩,⟨⟨Z772,(R (R (R (R (zp true [22,41,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),Z772,Z772⟩,⟨Z1617,(zp false [29,57] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 42 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [7,26,35] [] 0 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R (R Z1041 u88 88) u92 92),(zp false [3,24] [40] 1 0 (by decide)),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z2017 u40 40),(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1307,(zp false [9,53] [40] 1 0 (by decide)),Z1307,Z1307⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(m.conC 3 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1421,(zp false [20,33] [40] 1 0 (by decide)),Z1421,Z1421⟩,⟨(R Z2484 u128 128),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 24 5 (by decide))⟩,⟨⟨(R Z826 u78 78),(zp true [25,38,62] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u64 Z1640 64),(zp false [53,57] [46] 0 1 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(zu 51 1 [49,59,35] (by decide)),(zb 48 1 (by decide))⟩⟩,⟨⟨⟨Z151,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z151,Z151⟩,⟨Z1103,(zp false [5,20] [40] 1 0 (by decide)),Z1103,Z1103⟩,⟨(R u104 Z2086 104),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R u104 Z2086 104),(R u104 Z2086 104)⟩,bk107.2.2.2.2.1.2⟩,⟨⟨(R Z351 u87 87),(R (R (zp true [14,19,22] [] 0 0 (by decide)) u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1324,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),Z1324,Z1324⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 7 3 (by decide))⟩,⟨⟨(R Z587 u16 16),(zp true [21,25,37] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1468 29),(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨bk49.1.2.1.2.2.2,(zp false [20,24,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 28 4 (by decide))⟩,⟨⟨(R Z930 u81 81),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1774,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1774,Z1774⟩,bk113.2.2.2.1.1,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(zp true [7,11,37] [] 0 0 (by decide)),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z990,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z990,Z990⟩,⟨(R u104 Z1869 104),(zp false [3,29,53] [] 0 0 (by decide)),(R u104 Z1869 104),(R u104 Z1869 104)⟩,(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨Z191,(zp true [11,21,26] [] 0 0 (by decide)),Z191,Z191⟩,⟨Z1139,(zp false [6,24] [40] 1 0 (by decide)),Z1139,Z1139⟩,⟨Z2177,(zp false [6,18,29] [] 0 0 (by decide)),Z2177,Z2177⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R u104 Z394 104),(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1359 u92 92),(zp false [17,53] [40] 1 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 17 0 (by decide))⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u23 23) u87 87),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1575 29),(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨Z2574,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z2574,Z2574⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [7,19,59] [] 0 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1006,(zp false [20] [40,46] 1 0 (by decide)),Z1006,Z1006⟩,⟨Z1962,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z1962,Z1962⟩,bk49.2.2.2.1.1⟩,⟨⟨Z247,(zp true [11,25,41] [] 0 0 (by decide)),Z247,Z247⟩,⟨(R (R Z1226 u23 23) u56 56),(zp false [9,20] [40] 1 0 (by decide)),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u43 Z2225 43),(zp false [9,17,24] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z489,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z489,Z489⟩,⟨(R Z1408 u92 92),(zp false [18,33] [40] 1 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,24,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 20 5 (by decide))⟩,⟨⟨Z808,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u23 23) u87 87),Z808,Z808⟩,⟨(R (R Z1622 u87 87) u93 93),(zp false [30,54] [40] 1 0 (by decide)),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨Z2648,(zp false [29,33,51] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [7,31,35] [] 0 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(zp false [3,29] [46] 0 1 (by decide)),(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨(R u104 Z2028 104),(zp false [5,20,51] [] 0 0 (by decide)),(R u104 Z2028 104),(R u104 Z2028 104)⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨(R Z299 u78 78),(zp true [11,37,41] [] 0 0 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1311,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1311,Z1311⟩,⟨Z2242,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2242,Z2242⟩,(zb 3 1 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [19,37,41] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1426,(zp false [20,54] [40] 1 0 (by decide)),Z1426,Z1426⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 26 0 (by decide))⟩,⟨⟨Z883,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z883,Z883⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(zp false [3,5,20] [] 0 0 (by decide)),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,(R u120 (zu 51 1 [55,35,19] (by decide)) 120),(zb 51 2 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z161,Z161⟩,⟨Z1107,(zp false [5,29] [40] 0 0 (by decide)),Z1107,Z1107⟩,⟨(R u120 (R u104 Z2091 104) 120),(zp false [5,29,33] [] 0 0 (by decide)),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z356,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u23 23) u87 87),Z356,Z356⟩,⟨Z1330,(zp false [17,18] [40] 1 0 (by decide)),Z1330,Z1330⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 9 3 (by decide))⟩,⟨⟨Z596,(zp true [21,37,41] [] 0 0 (by decide)),Z596,Z596⟩,⟨(R u29 (R Z1489 u13 13) 29),(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),(R u29 (R Z1489 u13 13) 29),(R u29 (R Z1489 u13 13) 29)⟩,⟨bk49.1.2.2.2.1,(zp false [20,29,33] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 31 1 (by decide))⟩,⟨⟨(R Z934 u81 81),(zp true [31,37,59] [] 0 0 (by decide)),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1780 u97 97),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R Z1780 u97 97),(R Z1780 u97 97)⟩,bk113.2.1.2.2.2.1,(zb 57 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [7,11,62] [] 0 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z994,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z994,Z994⟩,⟨(R u104 Z1876 104),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u120 (zu 54 1 [55,52,38] (by decide)) 120)⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u23 23) u87 87),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1143 u88 88),(zp false [6,30] [40] 1 0 (by decide)),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2202,(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),Z2202,Z2202⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1365,(zp false [17,57] [40] 1 0 (by decide)),Z1365,Z1365⟩,⟨bk109.2.1.2.1.1,(zp false [17,18,29] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 17 4 (by decide))⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R (zp true [22,37,59] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1582,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z1582,Z1582⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u23 23) u87 87),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1018,(zp false [3,6] [46] 0 1 (by decide)),Z1018,Z1018⟩,⟨(R u104 Z1973 104),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),(R u104 Z1973 104),(R u104 Z1973 104)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u14 Z262 14),(zp true [11,26,41] [] 0 0 (by decide)),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1270,(zp false [9,24] [40] 1 0 (by decide)),Z1270,Z1270⟩,⟨bk107.2.1.1.1.1,(zp false [9,18,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨Z501,(zp true [19,26,41] [] 0 0 (by decide)),Z501,Z501⟩,⟨Z1412,(zp false [18,57] [40] 1 0 (by decide)),Z1412,Z1412⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,29,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 23 3 (by decide))⟩,⟨⟨Z812,(zp true [25,31,59] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1626,(zp false [33,54] [40] 1 0 (by decide)),Z1626,Z1626⟩,⟨(R Z2653 u56 56),(zp false [29,51,54] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(zb 44 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1095,(zp false [3,51] [46] 0 1 (by decide)),Z1095,Z1095⟩,⟨Z2048,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z2048,Z2048⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩,⟨⟨Z318,(zp true [11,38,59] [] 0 0 (by decide)),Z318,Z318⟩,⟨Z1316,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1316,Z1316⟩,⟨bk43.2.1.2.1.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 5 1 (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1431,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z1431,Z1431⟩,⟨bk113.1.1.1.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 27 0 (by decide))⟩,⟨⟨(R Z907 u17 17),(zp true [26,35,62] [] 0 0 (by decide)),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1731,(zp false [3,5,30] [] 0 0 (by decide)),Z1731,Z1731⟩,bk49.2.2.1.1.2.2,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨Z166,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z166,Z166⟩,⟨Z1111,(zp false [5,30] [40] 0 0 (by decide)),Z1111,Z1111⟩,⟨(R u120 (R u104 Z2095 104) 120),(zp false [5,29,57] [] 0 0 (by decide)),(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R (R Z375 u16 16) u40 40),(zp true [14,25,26] [] 0 0 (by decide)),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1340,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1340,Z1340⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 13 0 (by decide))⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [22,25,35] [] 0 0 (by decide)) u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u29 (R u14 Z1522 14) 29),(zp false [24,33] [40] 1 0 (by decide)),(R u29 (R u14 Z1522 14) 29),(R u29 (R u14 Z1522 14) 29)⟩,⟨bk49.1.2.2.2.2.1,(zp false [20,29,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨(R (R Z959 u17 17) u23 23),(zp true [31,41,47] [] 0 0 (by decide)),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(R (R (zl 53 0 [52,55,49,61,21] (by decide)) u56 56) u62 62),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z35,Z35⟩,⟨Z998,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z998,Z998⟩,⟨Z1887,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1887,Z1887⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [11,22,38] [] 0 0 (by decide)) u23 23) u87 87),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1212,(zp false [6,53] [40] 1 0 (by decide)),Z1212,Z1212⟩,⟨Z2206,(zp false [6,29,33] [] 0 0 (by decide)),Z2206,Z2206⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z459,(R (R (zp true [19,22,35] [] 0 0 (by decide)) u23 23) u87 87),Z459,Z459⟩,⟨Z1383,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z1383,Z1383⟩,⟨bk45.2.2.1.1.1,(zp false [17,20,30] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 18 2 (by decide))⟩,⟨⟨Z753,(R (R (R (R (zp true [22,38,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),Z753,Z753⟩,⟨Z1591,(zp false [29,51] [46] 0 1 (by decide)),Z1591,Z1591⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [7,22,62] [] 0 0 (by decide)) u23 23) u87 87),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R (R Z1036 u88 88) u92 92),(zp false [3,18] [40] 1 0 (by decide)),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u104 Z1985 104),(zp false [5,17,53] [] 0 0 (by decide)),(R u104 Z1985 104),(R u104 Z1985 104)⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨Z276,(zp true [11,31,38] [] 0 0 (by decide)),Z276,Z276⟩,⟨(R (R Z1302 u81 81) u93 93),(zp false [9,30] [40] 1 0 (by decide)),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨bk107.1.2.2.1.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R Z508 u78 78),(zp true [19,31,37] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1417,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1417,Z1417⟩,⟨Z2435,(zp false [17,29,54] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 24 1 (by decide))⟩,⟨⟨Z822,(zp true [25,37,59] [] 0 0 (by decide)),Z822,Z822⟩,⟨(R u64 Z1632 64),(zp false [51,54] [40] 1 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,(zu 51 1 [50,59,35] (by decide)),(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [7,37,47] [] 0 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1099,(zp false [3,57] [40] 1 0 (by decide)),Z1099,Z1099⟩,⟨(R u120 (R u104 Z2081 104) 120),(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R Z347 u87 87),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1320,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),Z1320,Z1320⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 6 0 (by decide))⟩,⟨⟨Z565,(R (R (zp true [21,22,26] [] 0 0 (by decide)) u23 23) u87 87),Z565,Z565⟩,⟨Z1435,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z1435,Z1435⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 27 5 (by decide))⟩,⟨⟨Z923,(zp true [26,38,62] [] 0 0 (by decide)),Z923,Z923⟩,⟨(R Z1755 u33 33),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R Z1755 u33 33),(R Z1755 u33 33)⟩,bk113.2.2.1.2.1,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨Z178,(zp true [11,19,31] [] 0 0 (by decide)),Z178,Z178⟩,⟨Z1115,(zp false [5,57] [46] 0 1 (by decide)),Z1115,Z1115⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,33,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩,⟨⟨Z380,(zp true [14,26,38] [] 0 0 (by decide)),Z380,Z380⟩,⟨Z1350,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1350,Z1350⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 13 4 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u14 Z1533 14),(zp false [24,57] [40] 1 0 (by decide)),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 33 3 (by decide))⟩,⟨⟨Z971,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z971,Z971⟩,⟨Z1837,(zp false [3,20,29] [] 0 0 (by decide)),Z1837,Z1837⟩,(R u120 (zu 53 1 [52,55,21] (by decide)) 120),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 63 3 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z986 u81 81),(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1859 u40 40),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨Z188,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z188,Z188⟩,⟨Z1130,(zp false [6,18] [40] 1 0 (by decide)),Z1130,Z1130⟩,⟨Z2174,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z2174,Z2174⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R u104 Z388 104),(zp true [14,35,62] [] 0 0 (by decide)),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R Z1355 u92 92),(zp false [17,33] [40] 1 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk109.2.1.1.1.1,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 14 3 (by decide))⟩,⟨⟨(R u14 Z688 14),(R (R (zp true [22,31,38] [] 0 0 (by decide)) u23 23) u87 87),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R (R Z1571 u78 78) u126 126),(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨bk113.2.1.1.1.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zp true [7,19,37] [] 0 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1003,(zp true [47,59,62] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R Z1939 u97 97),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R u120 (R u104 (zu 55 1 [53,51,39] (by decide)) 104) 120)⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [11,25,26] [] 0 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R Z1223 u23 23) u56 56),(zp false [9,17] [40] 1 0 (by decide)),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨bk43.1.2.2.1.1,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨(R u14 Z478 14),(zp true [19,25,38] [] 0 0 (by decide)),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1403,(zp false [18,29] [46] 0 1 (by decide)),Z1403,Z1403⟩,⟨bk109.2.2.1.1.1,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 20 2 (by decide))⟩,⟨⟨Z773,(R (R (zp true [22,41,62] [] 0 0 (by decide)) u23 23) u87 87),Z773,Z773⟩,⟨(R (R Z1619 u87 87) u93 93),(zp false [30,51] [46] 0 1 (by decide)),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [7,26,37] [] 0 0 (by decide)),Z88,Z88⟩,⟨Z1042,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1042,Z1042⟩,⟨(R Z2018 u40 40),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R Z2018 u40 40),(R Z2018 u40 40)⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨Z296,(zp true [11,35,41] [] 0 0 (by decide)),Z296,Z296⟩,⟨Z1308,(zp false [9,53] [46] 0 1 (by decide)),Z1308,Z1308⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,29,33] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 0 4 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [19,35,41] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1423,(zp false [20,33] [46] 0 1 (by decide)),Z1423,Z1423⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 25 1 (by decide))⟩,⟨⟨(R Z827 u78 78),(zp true [25,41,59] [] 0 0 (by decide)),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u64 Z1643 64),(zp false [54,57] [40] 1 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,(zu 51 1 [49,59,19] (by decide)),(zb 48 2 (by decide))⟩⟩,⟨⟨⟨Z158,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z158,Z158⟩,⟨Z1104,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),Z1104,Z1104⟩,⟨(R u120 (R u104 Z2087 104) 120),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1325,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),Z1325,Z1325⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 7 5 (by decide))⟩,⟨⟨(R Z588 u16 16),(zp true [21,25,41] [] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1471 29),(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨bk49.1.2.2.1.1,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 28 5 (by decide))⟩,⟨⟨(R Z931 u81 81),(zp true [31,35,47] [] 0 0 (by decide)),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1775,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z1775,Z1775⟩,bk113.2.2.1.2.2.2,(zb 54 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [7,11,41] [] 0 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z991,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z991,Z991⟩,⟨(R u104 Z1870 104),(zp false [3,29,54] [] 0 0 (by decide)),(R u104 Z1870 104),(R u104 Z1870 104)⟩,(R (R (zl 54 0 [55,52,50,62,22] (by decide)) u23 23) u56 56)⟩,⟨⟨Z192,(zp true [11,21,37] [] 0 0 (by decide)),Z192,Z192⟩,⟨Z1140,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z1140,Z1140⟩,⟨Z2178,(zp false [6,20,29] [] 0 0 (by decide)),Z2178,Z2178⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u104 Z397 104),(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1360,(zp false [17,53] [46] 0 1 (by decide)),Z1360,Z1360⟩,⟨bk109.1.2.2.1.1,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 17 1 (by decide))⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R (zp true [22,35,38] [] 0 0 (by decide)) u23 23) u87 87),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1576 29),(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨Z2575,(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),Z2575,Z2575⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1007,(zp false [54] [40,46] 1 0 (by decide)),Z1007,Z1007⟩,⟨(R Z1965 u40 40),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),(R Z1965 u40 40),(R Z1965 u40 40)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u14 Z249 14),(zp true [11,25,59] [] 0 0 (by decide)),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1227 u56 56),(zp false [9,20] [46] 0 1 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z495,(zp true [19,26,31] [] 0 0 (by decide)),Z495,Z495⟩,⟨(R Z1409 u92 92),(zp false [18,51] [40] 1 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 23 0 (by decide))⟩,⟨⟨Z809,(R (R (R (R (zp true [22,61,62] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),Z809,Z809⟩,⟨(R Z1623 u87 87),(zp false [33,51] [40] 1 0 (by decide)),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R Z2650 u56 56),(zp false [29,33,53] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zp true [7,31,37] [] 0 0 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨(R (R Z1091 u81 81) u87 87),(zp false [3,30] [46] 0 1 (by decide)),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R u104 Z2029 104),(zp false [5,20,53] [] 0 0 (by decide)),(R u104 Z2029 104),(R u104 Z2029 104)⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨Z300,(zp true [11,37,47] [] 0 0 (by decide)),Z300,Z300⟩,⟨Z1312,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1312,Z1312⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 3 2 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [19,37,59] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1427,(zp false [20,57] [40] 1 0 (by decide)),Z1427,Z1427⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 26 1 (by decide))⟩,⟨⟨(R Z904 u17 17),(zp true [26,31,35] [] 0 0 (by decide)),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1675 u88 88) u128 128),(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,(zu 51 1 [59,35,19] (by decide)),(zb 51 3 (by decide))⟩⟩,⟨⟨⟨Z162,(R (R (zp true [11,14,22] [] 0 0 (by decide)) u23 23) u87 87),Z162,Z162⟩,⟨Z1108,(zp false [5,29] [40] 1 0 (by decide)),Z1108,Z1108⟩,⟨(R u120 (R u104 Z2092 104) 120),(zp false [5,29,51] [] 0 0 (by decide)),(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z359,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u23 23) u87 87),Z359,Z359⟩,⟨Z1333,(zp false [17,18] [46] 0 1 (by decide)),Z1333,Z1333⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 11 0 (by decide))⟩,⟨⟨Z602,(zp true [21,37,59] [] 0 0 (by decide)),Z602,Z602⟩,⟨(R u29 (R Z1490 u13 13) 29),(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),(R u29 (R Z1490 u13 13) 29),(R u29 (R Z1490 u13 13) 29)⟩,⟨bk49.1.2.2.1.2.2,(zp false [20,29,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 31 2 (by decide))⟩,⟨⟨Z936,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z936,Z936⟩,⟨(R Z1781 u97 97),(zp false [3,17,29] [] 0 0 (by decide)),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(zl 52 1 [53,54,60,36,20] (by decide)),(zb 57 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u23 23) u87 87),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z995,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z995,Z995⟩,⟨Z1879,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),Z1879,Z1879⟩,(R u120 (zu 54 1 [55,50,62] (by decide)) 120)⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u23 23) u87 87),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1144 u88 88),(zp false [6,33] [40] 1 0 (by decide)),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2203,(R (zp false [6,23,51] [] 0 0 (by decide)) u88 88),Z2203,Z2203⟩,(m.sepC 62 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1369,(zp false [17,57] [46] 0 1 (by decide)),Z1369,Z1369⟩,⟨(R u109 Z2328 109),(zp false [17,18,51] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 17 5 (by decide))⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R (R (R (zp true [22,37,61] [] 0 0 (by decide)) u23 23) u62 62) u87 87) u126 126),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1584 29),(zp false [29,30] [46] 0 1 (by decide)),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨bk49.2.1.1.1.1,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u23 23) u87 87),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1019,(zp false [3,9] [40] 1 0 (by decide)),Z1019,Z1019⟩,⟨(R u104 Z1981 104),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u104 Z1981 104),(R u104 Z1981 104)⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z263,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z263,Z263⟩,⟨(R Z1278 u17 17),(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨Z505,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z505,Z505⟩,⟨Z1414,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z1414,Z1414⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,29,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 23 4 (by decide))⟩,⟨⟨Z813,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z813,Z813⟩,⟨Z1627,(zp false [33,57] [40] 1 0 (by decide)),Z1627,Z1627⟩,⟨(R Z2654 u56 56),(zp false [29,51,57] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [7,35,41] [] 0 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1096,(zp false [3,53] [40] 1 0 (by decide)),Z1096,Z1096⟩,⟨(R u104 Z2077 104),(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),(R u104 Z2077 104),(R u104 Z2077 104)⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨(R Z321 u23 23),(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1317,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1317,Z1317⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 5 2 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1432,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),Z1432,Z1432⟩,⟨bk113.1.1.1.2.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 27 1 (by decide))⟩,⟨⟨(R Z908 u17 17),(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1742,(zp false [3,5,54] [] 0 0 (by decide)),Z1742,Z1742⟩,bk49.2.1.2.2.2.2,(zb 53 1 (by decide))⟩⟩,⟨⟨⟨Z167,(zp true [11,14,62] [] 0 0 (by decide)),Z167,Z167⟩,⟨Z1112,(zp false [5,33] [46] 0 1 (by decide)),Z1112,Z1112⟩,⟨(R u104 Z2097 104),(zp false [5,30,33] [] 0 0 (by decide)),(R u104 Z2097 104),(R u104 Z2097 104)⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨(R (R Z377 u16 16) u40 40),(zp true [14,25,38] [] 0 0 (by decide)),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1341,(zp false [17,24] [40] 1 0 (by decide)),Z1341,Z1341⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zb 13 1 (by decide))⟩,⟨⟨Z613,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u23 23) u87 87),Z613,Z613⟩,⟨(R u29 (R u14 Z1525 14) 29),(zp false [24,51] [40] 1 0 (by decide)),(R u29 (R u14 Z1525 14) 29),(R u29 (R u14 Z1525 14) 29)⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,30,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 33 0 (by decide))⟩,⟨⟨(R Z960 u17 17),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u23 23) u87 87),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z999,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z999,Z999⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R (zl 54 1 [52,50,62,38,22] (by decide)) u87 87)⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [11,22,41] [] 0 0 (by decide)) u23 23) u87 87),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1213,(zp false [6,54] [40] 1 0 (by decide)),Z1213,Z1213⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,29,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zu 62 1 [60,58,54] (by decide))⟩,⟨⟨(R u14 Z466 14),(R (R (zp true [19,22,38] [] 0 0 (by decide)) u23 23) u87 87),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1385,(zp false [18,24] [40] 1 0 (by decide)),Z1385,Z1385⟩,⟨(R u45 (R u14 Z2333 14) 45),(zp false [17,20,53] [] 0 0 (by decide)),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(zb 18 3 (by decide))⟩,⟨⟨Z756,(R (R (zp true [22,38,62] [] 0 0 (by decide)) u23 23) u87 87),Z756,Z756⟩,⟨Z1604,(zp false [29,53] [40] 1 0 (by decide)),Z1604,Z1604⟩,⟨bk113.2.1.2.1.1,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [7,25,31] [] 0 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R (R Z1037 u88 88) u92 92),(zp false [3,20] [40] 1 0 (by decide)),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1988,(zp false [5,18,20] [] 0 0 (by decide)),Z1988,Z1988⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨Z283,(zp true [11,31,41] [] 0 0 (by decide)),Z283,Z283⟩,⟨(R Z1304 u81 81),(zp false [9,33] [40] 1 0 (by decide)),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨bk107.2.1.1.1.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(m.conC 1 (by decide))⟩,⟨⟨(R Z510 u78 78),(zp true [19,31,41] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1418,(zp false [20,29] [40] 1 0 (by decide)),Z1418,Z1418⟩,⟨(R (R Z2457 u16 16) u40 40),(zp false [17,29,57] [] 0 0 (by decide)),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(zb 24 2 (by decide))⟩,⟨⟨Z823,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z823,Z823⟩,⟨(R u64 Z1634 64),(zp false [51,57] [40] 1 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(zu 51 1 [50,59,19] (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [7,37,59] [] 0 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1100,(zp false [5,9] [46] 0 1 (by decide)),Z1100,Z1100⟩,⟨(R u120 (R u104 Z2083 104) 120),(zp false [5,24,29] [] 0 0 (by decide)),(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z348,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z348,Z348⟩,⟨Z1321,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),Z1321,Z1321⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 6 4 (by decide))⟩,⟨⟨Z573,(R (R (zp true [21,22,41] [] 0 0 (by decide)) u23 23) u87 87),Z573,Z573⟩,⟨Z1437,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z1437,Z1437⟩,⟨bk113.1.2.1.1.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 28 0 (by decide))⟩,⟨⟨Z924,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z924,Z924⟩,⟨(R Z1756 u33 33),(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R Z1756 u33 33),(R Z1756 u33 33)⟩,bk113.2.2.1.1.2.2,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨Z184,(zp true [11,19,37] [] 0 0 (by decide)),Z184,Z184⟩,⟨Z1126,(zp false [6,9] [40] 1 0 (by decide)),Z1126,Z1126⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,51,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨Z381,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z381,Z381⟩,⟨Z1351,(zp false [17,29] [40] 1 0 (by decide)),Z1351,Z1351⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(zb 13 5 (by decide))⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [22,25,62] [] 0 0 (by decide)) u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1556,(R (zp false [27,29] [40] 0 0 (by decide)) u92 92),Z1556,Z1556⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 33 4 (by decide))⟩,⟨⟨Z982,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z982,Z982⟩,⟨Z1841,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1841,Z1841⟩,(zu 53 1 [52,37,21] (by decide)),(zb 62 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
