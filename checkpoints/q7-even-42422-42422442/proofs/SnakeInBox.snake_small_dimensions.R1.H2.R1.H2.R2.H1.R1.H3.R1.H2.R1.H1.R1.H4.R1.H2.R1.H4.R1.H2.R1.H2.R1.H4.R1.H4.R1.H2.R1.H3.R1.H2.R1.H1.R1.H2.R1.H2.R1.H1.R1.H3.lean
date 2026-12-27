import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s32450 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 87970460073998) (lf 90117)) (node (lf 1008911880453079184) (lf 9150359758868735950864) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11658630516849915559964) (lf 864777994169171998) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1013431976714764448) (lf 122604942131212) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 92918464454789) (lf 1008913528579162128) (lf 93469226172458) (lf 92918464454789)) (node (lf 57728186064937) (lf 6420241640352802766872) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111478853765) (lf 7822203208151649861676) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241449) (lf 122606687027238) (lf 15638241449) (lf 15638241449))) (node (node (lf 113810124955783) (lf 878300894926897196) (lf 855775192826642470) (lf 113810124955783)) (node (lf 61026049777679) (lf 954849988058529820) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 7822338317239982850094) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136905641205973) (lf 630578719991365640) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671546515) (lf 954873085252239432) (lf 10671546515) (lf 10671546515)) (node (lf 134152566751380) (lf 139646432919580) (lf 134152566751380) (lf 134152566751380)) (node (lf 2023635) (lf 1144037459110920250) (lf 2023635) (lf 2023635)) (node (lf 3219847) (lf 1071931485487497224) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3539287) (lf 855761998687174670) (lf 1597579)) (node (lf 95119098552453) (lf 1008885487811117072) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823216705583) (lf 9150539910550412492830) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990887) (lf 122605076348942) (lf 1990887) (lf 1990887))) (node (node (lf 2885902347) (lf 107212987154460) (lf 855781796473192498) (lf 2885902347)) (node (lf 90068884478223274941366282) (lf 7527055291976643887128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 9150404810258172526636) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 134155385258026) (lf 16846250155) (lf 16846250155))) (node (node (lf 26939175837705) (lf 107214061125678) (lf 855777391849898026) (lf 26939175837705)) (node (lf 1071961176664260774) (lf 783720896249823260) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781650092016033906830) (lf 1116991671687921716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 801728703729385480) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954912905) (lf 684626312090026000) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642742935) (lf 1008918473160097820) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901705) (lf 9371873836529263165504) (lf 8120901705) (lf 8120901705)) (node (lf 3424537) (lf 738678309214519308) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 6567779561946705330196) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 774702701744455704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 864796144030826654) (lf 900812289283145768) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638241445) (lf 1004410478975811604) (lf 15638241445) (lf 15638241445))) (node (node (lf 80999653353768227677749252) (lf 113262784528412) (lf 130852622024784) (lf 80999653353768227677749252)) (node (lf 3020251149) (lf 900803493190123544) (lf 3020251149) (lf 3020251149)) (node (lf 1044953874296258756) (lf 9150503889449974857772) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040943823) (lf 1044957721042681906) (lf 16040943823) (lf 16040943823))) (node (node (lf 87970662170760) (lf 878307492667850806) (lf 5369167920) (lf 87970662170760)) (node (lf 1466419) (lf 900815587817930780) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1144014369366425654) (lf 1744981) (lf 1744981)) (node (lf 136905641238745) (lf 747672308692598792) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1946329101) (lf 900799095143366672) (lf 1946329101) (lf 1946329101)) (node (lf 66524279136297) (lf 7527028273677414498334) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558297153620230170) (lf 9371900864724097204300) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3309861) (lf 1098968478427414540) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 882786896194338836) (lf 11208417415)) (node (lf 31338833174565) (lf 7084261376612771282968) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953567392) (lf 7600977385056530694184) (lf 12953567392) (lf 12953567392)) (node (lf 16040911047) (lf 15839518880) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 900827138461597726) (lf 90165322580004) (lf 1171471)) (node (lf 34637904994347) (lf 7822338305145354944536) (lf 34637904994347) (lf 34637904994347)) (node (lf 42336231399437) (lf 7822239238048180518958) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973843176) (lf 134155385421886) (lf 15973843176) (lf 15973843176))) (node (node (lf 117108257235077) (lf 116561319460922) (lf 1098982774628925490) (lf 117108257235077)) (node (lf 3825639475) (lf 1144013269854748700) (lf 3825639475) (lf 3825639475)) (node (lf 778329) (lf 1116998268757737530) (lf 778329) (lf 778329)) (node (lf 140204310388927) (lf 134149545787400) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8191210140627843104910) (lf 756683906128085008) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341803) (lf 6641611579735509680158) (lf 4228341803) (lf 4228341803)) (node (lf 15101305045) (lf 1004400582565707784) (lf 15101305045) (lf 15101305045)) (node (lf 3260721) (lf 855760899175481356) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 155659) (lf 3408207) (lf 747675606690611214) (lf 155659)) (node (lf 319523) (lf 7379481334988652527632) (lf 319523) (lf 319523)) (node (lf 35738356244511) (lf 1008893184392511518) (lf 35738356244511) (lf 35738356244511)) (node (lf 843877) (lf 1004407179904008204) (lf 843877) (lf 843877))) (node (node (lf 110512261177481) (lf 774708756306296856) (lf 93469226434602) (lf 110512261177481)) (node (lf 128104447402149) (lf 7379472332187444281368) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 6715425585324827770924) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016041) (lf 1044957720237375526) (lf 16712016041) (lf 16712016041))) (node (node (lf 7600770206283894702214) (lf 900814494413422636) (lf 1071947978161651750) (lf 7600770206283894702214)) (node (lf 91277957943849737030778894) (lf 774711497837576220) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028331806795) (lf 9371873826633658515502) (lf 61028331806795) (lf 61028331806795)) (node (lf 1117027414004498644) (lf 639585917098639368) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12282159239) (lf 954875284275494988) (lf 12282159239) (lf 12282159239)) (node (lf 34638441930803) (lf 954868679756480540) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023623) (lf 7822320312737077985344) (lf 2023623) (lf 2023623)) (node (lf 3293449) (lf 720654015100207116) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3318163) (lf 855761999895183374) (lf 1089541)) (node (lf 99517413499013) (lf 7527136352371890192400) (lf 99517413499013) (lf 99517413499013)) (node (lf 69823216672799) (lf 7084333443002902364200) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925315) (lf 1004410478573158414) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 107213926793244) (lf 1071954578587369522) (lf 11476770955)) (node (lf 129204361732267) (lf 810731499703140376) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535120437257) (lf 927836086473277484) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726061) (lf 122608297689136) (lf 15906726061) (lf 15906726061))) (node (node (lf 10035244958226898321416) (lf 1116999921649516590) (lf 129753780977706) (lf 10035244958226898321416)) (node (lf 26941189365777) (lf 864785690750451740) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750412361) (lf 7822284277342989189172) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783975) (lf 87970057682952) (lf 17114783975) (lf 17114783975))) (node (node (lf 972865490711134356) (lf 7600743184681767469072) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1107989974220161174) (lf 1008919572671741980) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564368585) (lf 9150593972437638709312) (lf 14564368585) (lf 14564368585)) (node (lf 3391773) (lf 801728703997820940) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 1098968478964285460) (lf 13221666949)) (node (lf 127005338443943) (lf 83566776254488) (lf 127005338443943) (lf 127005338443943)) (node (lf 9371810785588483047582) (lf 1116985074618155048) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443547845) (lf 116009618112550) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743115) (lf 123158389325852) (lf 134155989155944) (lf 95117487743115)) (node (lf 3020201997) (lf 1008889885857628184) (lf 3020201997) (lf 3020201997)) (node (lf 1044953874296258696) (lf 9150539918246993887276) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040911023) (lf 122608700391480) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 1008906383028650038) (lf 1044939574134423600) (lf 10403094675)) (node (lf 92487031301390908245950482) (lf 1008901980485435420) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771141) (lf 8265006136212335362102) (lf 134704738771141) (lf 134704738771141)) (node (lf 1121531563521933528) (lf 765686706665242632) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551960982613777399830) (lf 1008885487810871312) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 66524816023605) (lf 9371702681051725103134) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056413) (lf 9371900865823608832078) (lf 2056413) (lf 2056413)) (node (lf 3227943) (lf 765688905688498188) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541666230281) (lf 107212047613968) (lf 765702107344224292) (lf 22541666230281)) (node (lf 26940786663433) (lf 9150296712871999160344) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581216) (lf 8265069178910537269288) (lf 1581216) (lf 1581216)) (node (lf 9076870068535266164902) (lf 1004396186398179364) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863667727) (lf 1008913529518686238) (lf 801730897383931940) (lf 43433863667727)) (node (lf 26941189316623) (lf 9371954879332323426328) (lf 26941189316623) (lf 26941189316623)) (node (lf 1495239061920104460) (lf 954858784151781422) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1933544) (lf 129757943160936) (lf 1933544) (lf 1933544))) (node (node (lf 954846693886673028) (lf 136352529055802) (lf 134153572483128) (lf 954846693886673028)) (node (lf 3557187605) (lf 918834384642424860) (lf 3557187605) (lf 3557187605)) (node (lf 680007) (lf 1117002666804314170) (lf 680007) (lf 680007)) (node (lf 1148553160883421374) (lf 882780298319167496) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 106113677910169) (lf 7822176171160722800656) (lf 106113677910169) (lf 106113677910169)) (node (lf 532539) (lf 8264925058224903012382) (lf 532539) (lf 532539)) (node (lf 794719) (lf 122604673957896) (lf 794719) (lf 794719)) (node (lf 3359031) (lf 129751767711756) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 765690005736996878) (lf 1335429)) (node (lf 1368227) (lf 7084360451406527102992) (lf 1368227) (lf 1368227)) (node (lf 69823350956087) (lf 7527136360068471586846) (lf 69823350956087) (lf 69823350956087)) (node (lf 942183) (lf 1044957718492545036) (lf 942183) (lf 942183))) (node (node (lf 7379454313395251101828) (lf 878301993096364056) (lf 10737877040) (lf 7379454313395251101828)) (node (lf 127554691580068) (lf 8264916047727113371672) (lf 127554691580068) (lf 127554691580068)) (node (lf 5302198343) (lf 8264952087519248678956) (lf 5302198343) (lf 5302198343)) (node (lf 1925227) (lf 122606955397162) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574514024582) (lf 1008900885470511148) (lf 91264834273318) (lf 7600842271574514024582)) (node (lf 105015105904783) (lf 92362869375004) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929465358) (lf 7084369478396991160372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1103514964915290292) (lf 7231763262812585050120) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330428896601853558792) (lf 1117015863829921888) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93694038668630720082395158) (lf 918844280247222300) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 7600977398250670227520) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 639588118269378572) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 738678309751390228) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 7527172381168909221904) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140200686117047) (lf 9150395800859894513704) (lf 140200686117047) (lf 140200686117047)) (node (lf 1597603) (lf 1044957718626762766) (lf 1597603) (lf 1597603))) (node (node (lf 11476885643) (lf 100066497314844) (lf 15839002680) (lf 11476885643)) (node (lf 1053936882281627786) (lf 9150395792063801491480) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135164195684672269221896) (lf 1144008871808286764) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906480301) (lf 127558314950704) (lf 15906480301) (lf 15906480301))) (node (node (lf 10035389090457605734408) (lf 864790095440904244) (lf 1071950177184972842) (lf 10035389090457605734408)) (node (lf 26941055115281) (lf 954857684640038940) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535388905489) (lf 9150485879449511854132) (lf 44535388905489) (lf 44535388905489)) (node (lf 2039929) (lf 6125057697579801018376) (lf 2039929) (lf 2039929))) (node (node (lf 2080612379) (lf 711647907975233552) (lf 2080612379) (lf 2080612379)) (node (lf 35737953558581) (lf 1117009263874179100) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711950553) (lf 8265069196502723313736) (lf 16711950553) (lf 16711950553)) (node (lf 3408159) (lf 1044923083876270092) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3539321) (lf 801722101290909716) (lf 2617319431)) (node (lf 127005875298439) (lf 954846689523630104) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592305) (lf 7600923341861002149928) (lf 4362592305) (lf 4362592305)) (node (lf 7449944167) (lf 14966587440) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552868493) (lf 139651063988252) (lf 7010510435711887654948) (lf 112711552868493)) (node (lf 130303739076749) (lf 7527136356769936703512) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893214411) (lf 6715425586424339398702) (lf 13893214411) (lf 13893214411)) (node (lf 140203773485263) (lf 130856849883192) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 29139004497941) (lf 105564055535674) (lf 1044942872669356080) (lf 29139004497941)) (node (lf 133602810945683) (lf 98959939239964) (lf 133602810945683) (lf 133602810945683)) (node (lf 121510330671253) (lf 9371900852629469298742) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114816747) (lf 765686708812726280) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357615255) (lf 6346391609265000529936) (lf 88521357615255) (lf 88521357615255)) (node (lf 35737953443865) (lf 774706001218994206) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 1004379691844468744) (lf 1826971) (lf 1826971)) (node (lf 3195179) (lf 7231889365801174908940) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79790579942186610048679940) (lf 878297594512916496) (lf 90170691551268) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 756688304174596120) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 9371954888128416448552) (lf 1663171) (lf 1663171)) (node (lf 13282128667113555558440) (lf 1004410480049553444) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96216999387271) (lf 92369915953192) (lf 855774093315080228) (lf 96216999387271)) (node (lf 61026184060943) (lf 783713199668314140) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871693) (lf 7379562416274619760686) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662515) (lf 16376496351) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 918841539252813888) (lf 882809985938522174) (lf 1237015)) (node (lf 31339638464533) (lf 1144014369366392860) (lf 31339638464533) (lf 31339638464533)) (node (lf 974871) (lf 1117004865827602490) (lf 974871) (lf 974871)) (node (lf 1040449) (lf 1071931485487300616) (lf 1040449) (lf 1040449))) (node (node (lf 123708011454623) (lf 6641602564839673528336) (lf 123708011454623) (lf 123708011454623)) (node (lf 483373) (lf 810734798238023710) (lf 483373) (lf 483373)) (node (lf 1843423) (lf 134155384979464) (lf 1843423) (lf 1843423)) (node (lf 3277113) (lf 76971183112204) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 855761998687109134) (lf 1335431)) (node (lf 88255274414894044227608610) (lf 864770297587777552) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 34638576148527) (lf 9150449838557864919070) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990885) (lf 122606285078542) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 918841536568459288) (lf 15839002672) (lf 1138699)) (node (lf 1400875) (lf 6715398552731947221016) (lf 1400875) (lf 1400875)) (node (lf 15503843527) (lf 7527091331768779194412) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 122606955659306) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898509) (lf 810743601377476654) (lf 1044926379995037734) (lf 44531361898509)) (node (lf 131404458746023) (lf 954855485616750620) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071978770998051014) (lf 918833285130829876) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 738678308946083848) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573028832560988168) (lf 684626310076760080) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015642841255) (lf 1117002666804314140) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 9371864829330008408128) (lf 5973385241) (lf 5973385241)) (node (lf 3457297) (lf 6272559594774731063308) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3228009) (lf 882793497827508244) (lf 9463472261)) (node (lf 1368103) (lf 9150512881256066826256) (lf 1368103) (lf 1368103)) (node (lf 105015642808479) (lf 7600878305864728363048) (lf 105015642808479) (lf 105015642808479)) (node (lf 6778560549) (lf 1004393986301149204) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957921293) (lf 105564055535644) (lf 1044939577892864062) (lf 24740957921293)) (node (lf 3288703019) (lf 7379517368183718068248) (lf 3288703019) (lf 3288703019)) (node (lf 128106595147913) (lf 8265042159511796252716) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438094895) (lf 16376389680) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 88520417976457) (lf 1116999922052169780) (lf 1044928579018293290) (lf 88520417976457)) (node (lf 11215841098488869093392) (lf 810743593928343580) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1745107) (lf 864791188308705334) (lf 1745107) (lf 1745107)) (node (lf 8121032761) (lf 738665111048454152) (lf 8121032761) (lf 8121032761))) (node (node (lf 10671579275) (lf 810727101253779472) (lf 10671579275) (lf 10671579275)) (node (lf 35737953558569) (lf 1144050653250650140) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711884953) (lf 7822347340931912024140) (lf 16711884953) (lf 16711884953)) (node (lf 3522847) (lf 738667307924226060) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 81369229623316) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 6198817661073102192664) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362543153) (lf 7527172394363048755240) (lf 4362543153) (lf 4362543153)) (node (lf 16577798375) (lf 14966587448) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046280383705464964) (lf 878301993499017246) (lf 765702100364902436) (lf 7527046280383705464964)) (node (lf 129753983303820) (lf 9150449835259330035736) (lf 129753983303820) (lf 129753983303820)) (node (lf 13893197963) (lf 8264952088618760306734) (lf 13893197963) (lf 13893197963)) (node (lf 140203773255855) (lf 122608297836606) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 99516071190675) (lf 112163272884282) (lf 16376496176) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 927840484519739420) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117540287063797563540) (lf 918839882200645690) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523735103) (lf 882780298319101960) (lf 8523735103) (lf 8523735103))) (node (node (lf 105014166282383) (lf 9150296708473952649232) (lf 105014166282383) (lf 105014166282383)) (node (lf 94298575369917379513745432) (lf 7822194193255813709854) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2056395) (lf 1004392885984198664) (lf 2056395) (lf 2056395)) (node (lf 3457327) (lf 8781415867995595816972) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110510650499207) (lf 107212047859728) (lf 91270202916902) (lf 110510650499207)) (node (lf 31338833158153) (lf 7600815246673852039192) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 783720897055146028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835915977) (lf 1071979317867429924) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 96217938911371) (lf 1008913530189774888) (lf 1098982773689401380) (lf 96217938911371)) (node (lf 34637770743823) (lf 864777994168942620) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306960629901) (lf 8265006131814288850990) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224480056519836713138) (lf 630578717843881992) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 1116999922857476160) (lf 134153169928254) (lf 10268893331)) (node (lf 134702322573461) (lf 113254932627484) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777863) (lf 1008922871206674490) (lf 1777863) (lf 1777863)) (node (lf 991297) (lf 8560145008904202862600) (lf 991297) (lf 991297))) (node (node (lf 123708011454609) (lf 7379472327789397770256) (lf 123708011454609) (lf 123708011454609)) (node (lf 532509) (lf 7084369466302363254814) (lf 532509) (lf 532509)) (node (lf 1843297) (lf 122606285062156) (lf 1843297) (lf 1843297)) (node (lf 3293509) (lf 1062957273594757132) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 801728704132038670) (lf 155653)) (node (lf 8265006124671624741008) (lf 9371720687753653223440) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1564735) (lf 900806791725006878) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764448) (lf 1004400582834143244) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 92919001325701) (lf 107212584484888) (lf 801734202898137130) (lf 92919001325701)) (node (lf 57727649128457) (lf 6641602569237720039448) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377247941) (lf 8264925065921484406828) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835899593) (lf 1004407181648838694) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113811198697607) (lf 819749701120606252) (lf 91264834207782) (lf 113811198697607)) (node (lf 61027123585039) (lf 1008893184392282140) (lf 61027123585039) (lf 61027123585039)) (node (lf 8707854107422429315212) (lf 9150503890549486485550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905641205941) (lf 720654014831771656) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12282159251) (lf 1008916280780783688) (lf 12282159251) (lf 12282159251)) (node (lf 1098977826827436180) (lf 900825483422728220) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827015) (lf 1144050653250650170) (lf 1827015) (lf 1827015)) (node (lf 3252619) (lf 134149546049544) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3359067) (lf 78070694739982) (lf 1335443)) (node (lf 125905692598437) (lf 1116971880478621712) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705567) (lf 9371900839435329765406) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892547) (lf 116008006647822) (lf 1892547) (lf 1892547))) (node (node (lf 5033517067) (lf 92369915805724) (lf 97867272945714) (lf 5033517067)) (node (lf 90068884532266470469812234) (lf 9150368770466037219352) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 40136939708425) (lf 9371765739143089799212) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 122607492284464) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361882121) (lf 878307492130979886) (lf 882798990016774186) (lf 44531361882121)) (node (lf 1071952929991475342) (lf 810742494416699420) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523156041) (lf 1144013269854797876) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130743) (lf 87970057486344) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307817394313) (lf 7084234350616960499728) (lf 119307817394313) (lf 119307817394313)) (node (lf 135802505322663) (lf 1117004865827602460) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 8265096213702441074752) (lf 5973286937) (lf 5973286937)) (node (lf 3473689) (lf 747685508469276684) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 738671706507608084) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 783709901133414424) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1144019871287656622) (lf 927833887450021928) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16443613413) (lf 1044957719029415956) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000834017446539126980612) (lf 116559171977244) (lf 16375873616) (lf 81000834017446539126980612)) (node (lf 3288703013) (lf 918817891968040984) (lf 3288703013) (lf 3288703013)) (node (lf 972888033719779464) (lf 8265069181109560524844) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943791) (lf 129757338812466) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662154376) (lf 900827140072210486) (lf 127550328602672) (lf 87970662154376)) (node (lf 32439284441139) (lf 918829986595848220) (lf 32439284441139) (lf 32439284441139)) (node (lf 1531272257522516036) (lf 7527136373262611120182) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1121531563521933528) (lf 7010510420318724866056) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1279038238836817932) (lf 918813493921284112) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 66524279136281) (lf 7600815249972386922526) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827037) (lf 9371954907919625748556) (lf 1827037) (lf 1827037)) (node (lf 3326245) (lf 6272640659568023879692) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 1071938082557263892) (lf 13356032135)) (node (lf 22542605918217) (lf 7379409281792660979736) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581246) (lf 7822338313941447966760) (lf 1581246) (lf 1581246)) (node (lf 16040911015) (lf 130856850292846) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603766799) (lf 918841536971112478) (lf 1044925280483147812) (lf 25840603766799)) (node (lf 26941189349391) (lf 9150512885654113337368) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 8264961095818015064110) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973843176) (lf 129757338959940) (lf 15973843176) (lf 15973843176))) (node (node (lf 117110136316053) (lf 123156241842234) (lf 882809985133166648) (lf 117110136316053)) (node (lf 31339638579237) (lf 100059450884124) (lf 31339638579237) (lf 31339638579237)) (node (lf 729159) (lf 1144019866924613690) (lf 729159) (lf 729159)) (node (lf 1148555360443678942) (lf 801715504221143048) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8191210140627843072142) (lf 7084306408210998558736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 3959840811) (lf 6715398556030482104350) (lf 3959840811) (lf 3959840811)) (node (lf 15101305037) (lf 122604673761288) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 882782497342357516) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1106053) (lf 3440975) (lf 747675607227482126) (lf 1106053)) (node (lf 352291) (lf 9150368766067990708240) (lf 352291) (lf 352291)) (node (lf 69823350956091) (lf 1116979577060016158) (lf 69823350956091) (lf 69823350956091)) (node (lf 876645) (lf 1004410478438940684) (lf 876645) (lf 876645))) (node (node (lf 110512261243017) (lf 878296495538143256) (lf 1044928582776586282) (lf 110512261243017)) (node (lf 128104447402121) (lf 7527046284777389129752) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670170696942895236) (lf 810742494819418156) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638012073) (lf 129757338714150) (lf 15638012073) (lf 15638012073))) (node (node (lf 7600842263877932630150) (lf 900827139401121836) (lf 134151559053350) (lf 7600842263877932630150)) (node (lf 105015105904807) (lf 783718697226534940) (lf 105015105904807) (lf 105015105904807)) (node (lf 61028331806735) (lf 9150539919346505515054) (lf 61028331806735) (lf 61028331806735)) (node (lf 1117027414004498612) (lf 6567680476157833232392) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 6715326495144419672198) (lf 1117004870861127756) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772796967) (lf 1008911876090232860) (lf 31339772796967) (lf 31339772796967)) (node (lf 1630359) (lf 8265042170506912530496) (lf 1630359) (lf 1630359)) (node (lf 3178765) (lf 6051171644292049518604) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3375457) (lf 882783597659455502) (lf 872488965)) (node (lf 125906229502117) (lf 8265006115321614434320) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216607263) (lf 7379481348182792060968) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925283) (lf 78070896263182) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 107214061027356) (lf 104464342564920) (lf 13624254603)) (node (lf 783720904639398026) (lf 7084360455804573614104) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 57729259970569) (lf 954857684640153644) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307900154029) (lf 116011630624816) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10035389073414974177288) (lf 1144021519413788718) (lf 134151827488810) (lf 10035389073414974177288)) (node (lf 35737416622121) (lf 900814488306286620) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523123217) (lf 9150449850652492824628) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114783927) (lf 1044923083607834632) (lf 17114783927) (lf 17114783927))) (node (node (lf 972861642219094152) (lf 7822104113566684741648) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107986125593821334) (lf 1117005965339246620) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885013) (lf 9371954901322555981888) (lf 16711885013) (lf 16711885013)) (node (lf 3440925) (lf 87970325921804) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 747678905225494548) (lf 13221798021)) (node (lf 127005875314855) (lf 864774695634042904) (lf 127005875314855) (lf 127005875314855)) (node (lf 1144019320927797406) (lf 1144006672785031208) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16443547813) (lf 122606687879206) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787531) (lf 136350381572124) (lf 6272640672762163413028) (lf 112709673787531)) (node (lf 95119232770189) (lf 1116976278525132824) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296242312) (lf 9150593961442522431532) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 17114718415) (lf 14965932088) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 1008913531129298998) (lf 129755123269680) (lf 12013707411)) (node (lf 92487031319405306755432466) (lf 1116988373152940060) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311307415701) (lf 9150449851752004452406) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905708339416) (lf 765686707202113544) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10551960982613777399822) (lf 1116971880478375952) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 31339638497305) (lf 6420241643651337650206) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810587) (lf 9371954912317672259668) (lf 1810587) (lf 1810587)) (node (lf 3260711) (lf 6567806579146423091212) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133852274697) (lf 878288798419763216) (lf 90170691289124) (lf 40133852274697)) (node (lf 57727649128487) (lf 6420223625954293252120) (lf 57727649128487) (lf 57727649128487)) (node (lf 565315) (lf 9371873823335123632168) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 122606552743972) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723237347941498886) (lf 1116982328389730334) (lf 7010564478907416199204) (lf 81605370723237347941498886)) (node (lf 61026184060967) (lf 9372062965723380514840) (lf 61026184060967) (lf 61026184060967)) (node (lf 1495239061920055308) (lf 1008901980485533742) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1990771) (lf 1071984269629177960) (lf 1990771) (lf 1990771))) (node (node (lf 954862087250813074) (lf 139648916504634) (lf 127550328799288) (lf 954862087250813074)) (node (lf 29140480991253) (lf 954863182198259740) (lf 29140480991253) (lf 29140480991253)) (node (lf 974931) (lf 1144024264971190330) (lf 974931) (lf 974931)) (node (lf 9408965512754617893054) (lf 74772159856648) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863954585) (lf 8264898028930557345808) (lf 123705863954585) (lf 123705863954585)) (node (lf 3959857181) (lf 9150368773764572102686) (lf 3959857181) (lf 3959857181)) (node (lf 778319) (lf 1044957718224109576) (lf 778319) (lf 778319)) (node (lf 3424567) (lf 1071933684510490636) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 765690007347609614) (lf 1597573)) (node (lf 1400995) (lf 9150395787665754980368) (lf 1400995) (lf 1400995)) (node (lf 35738356146207) (lf 7600923336363444011038) (lf 35738356146207) (lf 35738356146207)) (node (lf 942187) (lf 129757338501132) (lf 942187) (lf 942187))) (node (node (lf 7379454317793297612932) (lf 107212584730648) (lf 104464342564912) (lf 7379454317793297612932)) (node (lf 1044928033423917192) (lf 9150359763266782461976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893181639) (lf 9371756731943835041836) (lf 13893181639) (lf 13893181639)) (node (lf 7449960491) (lf 122606955462698) (lf 7449960491) (lf 7449960491))) (node (node (lf 1187857) (lf 1008913530458210348) (lf 1044926379994841126) (lf 1187857)) (node (lf 131404458746027) (lf 864783491727163420) (lf 131404458746027) (lf 131404458746027)) (node (lf 100949364644900102929432590) (lf 9150404814656219037748) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117027413064843444) (lf 639585919246123016) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10330573011789929414664) (lf 1117015865977405536) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 93696104730989123407855654) (lf 927851479636181020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288981) (lf 7822338327135587500096) (lf 6510288981) (lf 6510288981)) (node (lf 3293455) (lf 8559928838321111941132) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 87970862727188) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 7822320286348798918672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691307167) (lf 819747495050919976) (lf 106115691307167) (lf 106115691307167)) (node (lf 8929278100447367282850) (lf 129757338517518) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624500363) (lf 107214597963804) (lf 130852622024760) (lf 13624500363)) (node (lf 1053937981793255562) (lf 9371756720948718764056) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 99135754527527676485877768) (lf 7527172396562072010796) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 130307497500845) (lf 15839420464) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79724190736521) (lf 954870335466537012) (lf 1062953977073090602) (lf 79724190736521)) (node (lf 35737416572945) (lf 1008900880973791260) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395921) (lf 7822338320538517733428) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147497) (lf 6272631650169745866760) (lf 8121147497) (lf 8121147497))) (node (node (lf 3959660571) (lf 756683904920027152) (lf 3959660571) (lf 3959660571)) (node (lf 31339772813353) (lf 1144030862041055260) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272217) (lf 9150539933640156676168) (lf 15101272217) (lf 15101272217)) (node (lf 3440927) (lf 129753110642700) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 7010564470111323176980) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 1008889885857382424) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 532543) (lf 8265006128515753967656) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 122607493185586) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835717) (lf 774708756708950046) (lf 747687703466000420) (lf 112711552835717)) (node (lf 95119165653132) (lf 7600923333064909127704) (lf 95119165653132) (lf 95119165653132)) (node (lf 15772262603) (lf 810743594331045934) (lf 15772262603) (lf 15772262603)) (node (lf 140203773485231) (lf 16376389688) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46731190542357) (lf 107215269134394) (lf 129755525972016) (lf 46731190542357)) (node (lf 133602945163411) (lf 864790088797028380) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206549) (lf 9371954895824997842998) (lf 134705007206549) (lf 134705007206549)) (node (lf 139654823035114) (lf 8560054936911655288840) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 88521357615247) (lf 711647909854298128) (lf 88521357615247) (lf 88521357615247)) (node (lf 66524816023593) (lf 7379472335485979164702) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728715) (lf 1004380791356112904) (lf 1728715) (lf 1728715)) (node (lf 3244331) (lf 765688907835981836) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760605864921497911300) (lf 810737552788455440) (lf 1044925284241702948) (lf 79791760605864921497911300)) (node (lf 31339370061861) (lf 7084306412609045069848) (lf 31339370061861) (lf 31339370061861)) (node (lf 1613893) (lf 9372062974519473537064) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 122606553006116) (lf 16712016103) (lf 16712016103))) (node (node (lf 96217938927759) (lf 107213658472488) (lf 90165322645540) (lf 96217938927759)) (node (lf 34637770743847) (lf 810734797835190300) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306960629957) (lf 7527136368864564609070) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846348531) (lf 5239505895649074839560) (lf 16846348531) (lf 16846348531))) (node (node (lf 2080579607) (lf 954870336271843392) (lf 8560172060188781084734) (lf 2080579607)) (node (lf 3557072917) (lf 105557411708956) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038938879508502) (lf 954876376337989690) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523817057) (lf 134149545852936) (lf 8523817057) (lf 8523817057))) (node (node (lf 106113677861009) (lf 6715389541134645952528) (lf 106113677861009) (lf 106113677861009)) (node (lf 483357) (lf 9150395795362336374814) (lf 483357) (lf 483357)) (node (lf 1827023) (lf 1004380791624548364) (lf 1827023) (lf 1827023)) (node (lf 3178813) (lf 855760900383555596) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 78070694674446) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 900799095143612432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576148511) (lf 9371810767442782191646) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876163) (lf 1004392886386851854) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 954870333587488792) (lf 130852622024752) (lf 1006739467)) (node (lf 58827831894059) (lf 783709901938868248) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893165191) (lf 7600878308063751618604) (lf 13893165191) (lf 13893165191)) (node (lf 16846282987) (lf 1044957720505810986) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175854089) (lf 878300895061114926) (lf 134156257640486) (lf 26939175854089)) (node (lf 131403384938639) (lf 1008898681950502940) (lf 131403384938639) (lf 131403384938639)) (node (lf 999912930287337614) (lf 927840484519788596) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8523800631) (lf 747685508200841224) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573028832560971784) (lf 6198790635077291409424) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015642841239) (lf 1144024264971190300) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288969) (lf 7822347334334842257472) (lf 6510288969) (lf 6510288969)) (node (lf 3522833) (lf 666609713886167052) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 87970862989332) (lf 10000343173)) (node (lf 30239724216359) (lf 9372062961325334003728) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551833775) (lf 9150404808059149271080) (lf 140200551833775) (lf 140200551833775)) (node (lf 15906709733) (lf 1004396185324437524) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143965709) (lf 107215269134364) (lf 107762877595716) (lf 42333143965709)) (node (lf 26941055131661) (lf 7527091320773662916632) (lf 26941055131661) (lf 26941055131661)) (node (lf 119310502109321) (lf 9150485875051465343020) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503584176538450182190) (lf 122607492333618) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 720655664502898824) (lf 1144021519816441908) (lf 134156257673258) (lf 720655664502898824)) (node (lf 11215908654132681342992) (lf 819750793317302300) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728707) (lf 954863182198292534) (lf 1728707) (lf 1728707)) (node (lf 8120901689) (lf 8560027915313891016712) (lf 8120901689) (lf 8120901689))) (node (node (lf 86871821664394) (lf 819734300642738192) (lf 86871821664394) (lf 86871821664394)) (node (lf 35737953558553) (lf 6715371534432717832222) (lf 35737953558553) (lf 35737953558553)) (node (lf 680011) (lf 8265069198701746569292) (lf 680011) (lf 680011)) (node (lf 3178789) (lf 738667308461096972) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 134150351159316) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 6346391613663047041048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 532537) (lf 7600959370658021179432) (lf 532537) (lf 532537)) (node (lf 15638257863) (lf 116011228725310) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891648401546) (lf 89620801339422) (lf 1062942981553995812) (lf 918828891648401546)) (node (lf 129753983254668) (lf 9371810764144247308312) (lf 129753983254668) (lf 129753983254668)) (node (lf 8634004080183119200394) (lf 9150395804158429397038) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9372022478413690945710) (lf 1044957721847988286) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117108257235091) (lf 113260637044794) (lf 855781789896474674) (lf 117108257235091)) (node (lf 1089970077883973778) (lf 954862082686615580) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002018649834406036) (lf 927847081589604410) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884494345342271550) (lf 74772159791112) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 105014031999119) (lf 9371657637358869921808) (lf 105014031999119) (lf 105014031999119)) (node (lf 94300641436780481776877608) (lf 8264916051025648255006) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1663131) (lf 1004393985495842824) (lf 1663131) (lf 1663131)) (node (lf 3178801) (lf 1098971776962347020) (lf 3178801) (lf 3178801)))) (node (node (node (lf 110511187370119) (lf 878307490117713936) (lf 91270202982438) (lf 110511187370119)) (node (lf 57728185999397) (lf 7822176175558769311768) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747322053) (lf 7379481350381815316524) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835915945) (lf 1004396186532397094) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113810124955787) (lf 783720904101576748) (lf 765703199339659302) (lf 113810124955787)) (node (lf 61027123585067) (lf 900806791724777500) (lf 61027123585067) (lf 61027123585067)) (node (lf 1062970472097464516) (lf 9150449847353957941294) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136905641320661) (lf 630578718380752904) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671562903) (lf 1144019869408149568) (lf 1099005865178759230) (lf 10671562903)) (node (lf 134702322458773) (lf 116553870163996) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023641) (lf 1117009263874179130) (lf 2023641) (lf 2023641)) (node (lf 794689) (lf 882780299124572168) (lf 794689) (lf 794689))) (node (node (lf 864779649745617040) (lf 7527046280379342618640) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 434221) (lf 8264961087021922041886) (lf 434221) (lf 434221)) (node (lf 1585320401457315920) (lf 1004392886252634124) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408201) (lf 129751767973900) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 87970460139534) (lf 90119)) (node (lf 1008911880453030032) (lf 6641611572038928285712) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 35738356244535) (lf 918821190502924318) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958095008) (lf 122604942196748) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 92919001391241) (lf 878288798956634136) (lf 93469226237994) (lf 92919001391241)) (node (lf 57728185999369) (lf 6715389545532692463640) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172896167502018) (lf 9150368781461153497132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835899561) (lf 1004410480183771174) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113811198828687) (lf 94568939208748) (lf 1044926379994775590) (lf 113811198828687)) (node (lf 91276186993368266130636814) (lf 1116979577059786780) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062970472097415308) (lf 9371864819434403758126) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 136905641074869) (lf 6124958618387998687240) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10671546503) (lf 1144024269602144328) (lf 10671546503) (lf 10671546503)) (node (lf 134152566636692) (lf 918839882200645660) (lf 134152566636692) (lf 134152566636692)) (node (lf 2023647) (lf 7527172407557188288576) (lf 2023647) (lf 2023647)) (node (lf 3547567) (lf 134156257394696) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1044913185855307790) (lf 1597587)) (node (lf 99517145063557) (lf 1143993478645497872) (lf 99517145063557) (lf 99517145063557)) (node (lf 34638307647519) (lf 774711498777133096) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892515) (lf 122605076414478) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 107213658325020) (lf 1044932980823097394) (lf 9597722763)) (node (lf 90068884532267569981440010) (lf 9371729699350954491928) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259986953) (lf 864785690750566444) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 14160429104) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398541) (lf 954870335063883822) (lf 93463857463338) (lf 44533509398541)) (node (lf 1071961176664260750) (lf 819749693805658140) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412365) (lf 7379562419573154644020) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114783987) (lf 855771899257929736) (lf 17114783987) (lf 17114783987))) (node (node (lf 720660063086346376) (lf 7379382255796850196496) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 855784546461073558) (lf 1144026463994478620) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901657) (lf 9150539929242110165056) (lf 8120901657) (lf 8120901657)) (node (lf 3522841) (lf 765699906978791436) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 7010501419716539875348) (lf 13221601413)) (node (lf 100617059377319) (lf 810731499300290584) (lf 100617059377319) (lf 100617059377319)) (node (lf 1144019871287656606) (lf 954855485616898088) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15906676933) (lf 129757338566676) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017453136398098442) (lf 116561319460892) (lf 129757942644840) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 927825091356999704) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044945627757707400) (lf 9150512896649229615148) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17114718439) (lf 1071979318806954034) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422724115) (lf 918841538581725238) (lf 130849266139184) (lf 3422724115)) (node (lf 92484965266054652776169490) (lf 927837185984806940) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12544182333624451366932) (lf 7600923349557583544374) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136905708437736) (lf 747672310303211528) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1302559) (lf 927820693310242832) (lf 1302559) (lf 1302559)) (node (lf 35737953542185) (lf 8264898036627138740254) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810643) (lf 9372062994310682837068) (lf 1810643) (lf 1810643)) (node (lf 3162407) (lf 747674507178983436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 134156257493012) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 7526983234382605828120) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953567392) (lf 8265060171711282511912) (lf 12953567392) (lf 12953567392)) (node (lf 16577781927) (lf 16376389792) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 954870333990141982) (lf 129753378324516) (lf 43432789811215)) (node (lf 61026184060971) (lf 9150539907251877609496) (lf 61026184060971) (lf 61026184060971)) (node (lf 1495239061920104516) (lf 9371765740242601426990) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1949932) (lf 134155385471044) (lf 1949932) (lf 1949932))) (node (node (lf 117110136283269) (lf 123158389325882) (lf 104458973855800) (lf 117110136283269)) (node (lf 31339638579221) (lf 864791188308672540) (lf 31339638579221) (lf 31339638579221)) (node (lf 974937) (lf 954873077803057210) (lf 974937) (lf 974937)) (node (lf 1148555360443547838) (lf 801715505831755784) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8191210140077751713934) (lf 7527028265980833103888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362559541) (lf 783713200473751582) (lf 4362559541) (lf 4362559541)) (node (lf 14832804045) (lf 1004407179635572744) (lf 14832804045) (lf 14832804045)) (node (lf 3162419) (lf 76971183046668) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 7010510423617259749390) (lf 1138821)) (node (lf 417827) (lf 9371729694952907980816) (lf 417827) (lf 417827)) (node (lf 35738356211759) (lf 1144001175226892318) (lf 35738356211759) (lf 35738356211759)) (node (lf 942181) (lf 116007872626700) (lf 942181) (lf 942181))) (node (node (lf 6198790635083801870468) (lf 878297595049787416) (lf 129753781895210) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 7600833261072361553944) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172895966150788) (lf 7379508371979579588652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835670185) (lf 1071979318001647654) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7600842271574581174410) (lf 927848737165393964) (lf 801731996895559718) (lf 7600842271574581174410)) (node (lf 96218744414351) (lf 810740295393411100) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 9371954891426951331886) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1117027414004367540) (lf 639585917635510280) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1253401) (lf 1144026468625399884) (lf 1253401) (lf 1253401)) (node (lf 34638441930791) (lf 1116998268757737500) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023575) (lf 9150485886046581620800) (lf 2023575) (lf 2023575)) (node (lf 3195149) (lf 639588116121894924) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 1044913185855504398) (lf 2483101701)) (node (lf 125906229436549) (lf 9150449830861283524624) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691372719) (lf 810740295796162600) (lf 106115691372719) (lf 106115691372719)) (node (lf 1990851) (lf 122605076611086) (lf 1990851) (lf 1990851))) (node (node (lf 10403045515) (lf 98966985670684) (lf 10738073656) (lf 10403045515)) (node (lf 1053937981860438178) (lf 7379508360984463310872) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 57729796874249) (lf 1008900880973905964) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676941) (lf 122608700391472) (lf 15906676941) (lf 15906676941))) (node (node (lf 82209907429028706310520840) (lf 98966985719860) (lf 93463857528874) (lf 82209907429028706310520840)) (node (lf 26941189333009) (lf 918828887084204060) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750412305) (lf 9371810779537410097204) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781943) (lf 129753110609928) (lf 16577781943) (lf 16577781943))) (node (node (lf 972865490711134344) (lf 9150269686876188377104) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1107989974220062870) (lf 1144027563506122780) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564368537) (lf 9372062987713613070400) (lf 14564368537) (lf 14564368537)) (node (lf 3522845) (lf 882793497290637324) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3424633) (lf 765693303735009300) (lf 1105927)) (node (lf 100617059360903) (lf 900803493189877784) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 7379562412976084877352) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 122606956314666) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835723) (lf 136352529055772) (lf 747687701318516772) (lf 112711552835723)) (node (lf 130303739125925) (lf 1143997876692008984) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 9371954890327439704108) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 127558314950712) (lf 17114718383) (lf 17114718383))) (node (node (lf 7748434236364146507923) (lf 1116992774085738550) (lf 134153169780784) (lf 7748434236364146507923)) (node (lf 100617462112403) (lf 1144009971319816220) (lf 100617462112403) (lf 100617462112403)) (node (lf 134704738771093) (lf 9371810780636921724982) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905574121688) (lf 7010528434717234380808) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10551960982613777367054) (lf 1143993478645252112) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524279119913) (lf 6641602572536254922782) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827019) (lf 9372062998708729348180) (lf 1827019) (lf 1827019)) (node (lf 3326247) (lf 765688906225369100) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926016521) (lf 774708755769425936) (lf 801730904363253796) (lf 40134926016521)) (node (lf 31338833174537) (lf 6641584554839210524696) (lf 31338833174537) (lf 31338833174537)) (node (lf 1614019) (lf 9371900844932887904296) (lf 1614019) (lf 1614019)) (node (lf 66527500509225) (lf 122606552809508) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96216999387275) (lf 878297596123529256) (lf 801730898994544676) (lf 96216999387275)) (node (lf 34637904994319) (lf 756691601501437980) (lf 34637904994319) (lf 34637904994319)) (node (lf 130305886871749) (lf 1116988373153038382) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577896691) (lf 134155989672040) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087049461892) (lf 139651063988282) (lf 134155988697144) (lf 954862087049461892)) (node (lf 3825639461) (lf 1008906378532012060) (lf 3825639461) (lf 3825639461)) (node (lf 679959) (lf 954875276826345530) (lf 679959) (lf 679959)) (node (lf 1040505) (lf 1044909887320424456) (lf 1040505) (lf 1040505))) (node (node (lf 106113677910161) (lf 9371702673355143708688) (lf 106113677910161) (lf 106113677910161)) (node (lf 483381) (lf 9371729702649489375262) (lf 483381) (lf 483381)) (node (lf 1040479) (lf 129757338468360) (lf 1040479) (lf 1040479)) (node (lf 3506487) (lf 134149814222860) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 8560054940210190172174) (lf 1138823)) (node (lf 1466531) (lf 9371756716550672252944) (lf 1466531) (lf 1466531)) (node (lf 69823350956079) (lf 7822284265248361283614) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892581) (lf 1071979316256817164) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399558) (lf 878307490654584856) (lf 10738073648) (lf 7379454317793767399558)) (node (lf 127554691580040) (lf 9371720692151699734552) (lf 127554691580040) (lf 127554691580040)) (node (lf 15503794375) (lf 819749694074175532) (lf 15503794375) (lf 15503794375)) (node (lf 16040960235) (lf 1004407181917274154) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 1116987276527599660) (lf 129753512607782) (lf 9346855575561)) (node (lf 131403384971407) (lf 900812289282998300) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644899552838074382) (lf 864790088797077556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023543) (lf 666607515399782408) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988180) (lf 1144037463741677664) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93696104730989123407855638) (lf 954873077803057180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 8265060184905422045248) (lf 5973385289) (lf 5973385289)) (node (lf 3375377) (lf 1062927586780364812) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 801728704534691860) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 8265060158517142978576) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200686117039) (lf 7084369471799921393704) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876069) (lf 1071979316391034894) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 10939219996) (lf 16375873592) (lf 7453250302387237781643)) (node (lf 1417261) (lf 819738698957897752) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 7600959372857044434988) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1067481769849749676) (lf 15839518768) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 88520417992845) (lf 1008905283517022260) (lf 882798990822244394) (lf 88520417992845)) (node (lf 91880723694654925561987088) (lf 1116987273641295900) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750363153) (lf 9150512901047276126260) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147449) (lf 738665108900970504) (lf 8121147449) (lf 8121147449))) (node (node (lf 3959676955) (lf 774698303697944592) (lf 3959676955) (lf 3959676955)) (node (lf 31339772813337) (lf 1117015860944044060) (lf 31339772813337) (lf 31339772813337)) (node (lf 16711885001) (lf 9371900862525073948744) (lf 16711885001) (lf 16711885001)) (node (lf 3473695) (lf 134151157153804) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 801722102901522452) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 1116976278524887064) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 35738356228145) (lf 9150449844055423057960) (lf 35738356228145) (lf 35738356228145)) (node (lf 7449927719) (lf 10738098232) (lf 7449927719) (lf 7449927719))) (node (node (lf 774698310208405636) (lf 878296495940796446) (lf 8560036937906308562980) (lf 774698310208405636)) (node (lf 129753983303844) (lf 7822284261949826400280) (lf 129753983303844) (lf 129753983303844)) (node (lf 13758980235) (lf 7084360467899201519662) (lf 13758980235) (lf 13758980235)) (node (lf 140203773452495) (lf 1004410481794383934) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801155093) (lf 109962102112314) (lf 127550328799280) (lf 46732801155093)) (node (lf 819754100241744018) (lf 900818886352863260) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 134704470204565) (lf 9372062982216054931510) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089087) (lf 74770549178376) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282395) (lf 7084261372214724771856) (lf 105014166282395) (lf 105014166282395)) (node (lf 66524816023577) (lf 7527046288075924013086) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056403) (lf 1004384089891045384) (lf 2056403) (lf 2056403)) (node (lf 3309867) (lf 8560054939110678544396) (lf 3309867) (lf 3309867)))) (node (node (node (lf 84122371432583) (lf 878301992559493136) (lf 129753379242020) (lf 84122371432583)) (node (lf 26940786647049) (lf 7379454317788934766616) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412161093) (lf 6641611587432091074604) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257865) (lf 1044957720103157796) (lf 15638257865) (lf 15638257865))) (node (node (lf 113810124972175) (lf 878307491728326696) (lf 1044925280483213348) (lf 113810124972175)) (node (lf 25841409253391) (lf 819741997224149020) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 7600923345159537033262) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 720652915320127496) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 1008911880586788928) (lf 1098986073969164350) (lf 3691192343)) (node (lf 99517816152213) (lf 109955995090972) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777875) (lf 1008919572671742010) (lf 1777875) (lf 1777875)) (node (lf 8523620417) (lf 7231979435594699227144) (lf 8523620417) (lf 8523620417))) (node (node (lf 123705863905425) (lf 774698304637599760) (lf 123705863905425) (lf 123705863905425)) (node (lf 532533) (lf 9371756724247253647390) (lf 532533) (lf 532533)) (node (lf 2089183) (lf 1004384090159480844) (lf 2089183) (lf 2089183)) (node (lf 3350935) (lf 1098982772078788620) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1044913185855242254) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 918813493921529872) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823216705591) (lf 7822338308443889827870) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876131) (lf 1004393985898496014) (lf 1876131) (lf 1876131))) (node (node (lf 2885787659) (lf 1008913529116033048) (lf 16375873584) (lf 2885787659)) (node (lf 90067113590792198824411146) (lf 7084333434206809341976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486430125394151096454) (lf 7822239236948668891180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 129757338746922) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 878301994572759086) (lf 801734195516145706) (lf 44531361898505)) (node (lf 131404458745999) (lf 1116985074618007580) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978770998050958) (lf 954862082686664756) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130803) (lf 765699906710355976) (lf 16712130803) (lf 16712130803))) (node (node (lf 88520954929301) (lf 6346364587667236257808) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802505322675) (lf 927853678659469340) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120967257) (lf 8265069192104676802624) (lf 8120967257) (lf 8120967257)) (node (lf 3375385) (lf 7231790286609372577804) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074084997) (lf 3162479) (lf 1044923084413141012) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 711652306021744664) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551833759) (lf 9371765736944066543656) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443580645) (lf 122605479002132) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217707533) (lf 109964249595932) (lf 127554087092304) (lf 42334217707533)) (node (lf 3020251173) (lf 9150404799263056248856) (lf 3020251173) (lf 3020251173)) (node (lf 128106595131529) (lf 7822338316140471222316) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503516619794991923246) (lf 1004407182454145074) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 79724123619464) (lf 100066497347638) (lf 104457765847088) (lf 79724123619464)) (node (lf 11215908654132681310224) (lf 95661404307484) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1990867) (lf 1008906378532044854) (lf 1990867) (lf 1990867)) (node (lf 13872496543862660726840) (lf 6272640657369000624136) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15944730714125) (lf 79168729743376) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524816023607) (lf 756691602709479454) (lf 66524816023607) (lf 66524816023607)) (node (lf 679963) (lf 8265096220299510841420) (lf 679963) (lf 679963)) (node (lf 3195173) (lf 738667310071709708) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 855765298430066708) (lf 11208351879)) (node (lf 1384489) (lf 6420178589958019465240) (lf 1384489) (lf 1384489)) (node (lf 532529) (lf 7822320299542938452008) (lf 532529) (lf 532529)) (node (lf 15638257831) (lf 122608298491966) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891447050372) (lf 107212987383838) (lf 90163711967268) (lf 918828891447050372)) (node (lf 1433647) (lf 7822320290746845429784) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 819750793585803310) (lf 1679437) (lf 1679437)) (node (lf 16040960233) (lf 129757338910782) (lf 16040960233) (lf 16040960233))) (node (node (lf 117110136283283) (lf 113262784528442) (lf 97861904039986) (lf 117110136283283)) (node (lf 1089971177395601554) (lf 1008905279020367900) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9002984002601856041108) (lf 954868679756480570) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204578889919) (lf 1044909887320358920) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8191075032088930599054) (lf 6420223621556246741008) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 94300641436780481642561560) (lf 9150359766565317345310) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 2056347) (lf 1004396184519131144) (lf 2056347) (lf 2056347)) (node (lf 3211569) (lf 801717702841729036) (lf 3211569) (lf 3211569)))) (node (node (node (lf 110512261111943) (lf 900827137522073616) (lf 91270203179046) (lf 110512261111943)) (node (lf 57727112224777) (lf 9150341748868272947224) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 7527055302971760164908) (lf 112713432342661) (lf 112713432342661)) (node (lf 16712016101) (lf 122606686961702) (lf 16712016101) (lf 16712016101))) (node (node (lf 113811198697611) (lf 878297596391964716) (lf 765703199876530214) (lf 113811198697611)) (node (lf 61026049810447) (lf 918821190502694940) (lf 61026049810447) (lf 61026049810447)) (node (lf 990904631520952460) (lf 9371810776238875213870) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905641320629) (lf 7010393326728413020168) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10268893319) (lf 1144021520621748288) (lf 134153572581444) (lf 10268893319)) (node (lf 99517749035156) (lf 123151745237020) (lf 99517749035156) (lf 99517749035156)) (node (lf 1777815) (lf 1144030862041055290) (lf 1777815) (lf 1777815)) (node (lf 8120967233) (lf 1044909887320621064) (lf 8120967233) (lf 8120967233))) (node (node (lf 1008894837821472912) (lf 7600833256674315042832) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 434205) (lf 9150404802561591132190) (lf 434205) (lf 434205)) (node (lf 123709890961569) (lf 1004393985764278284) (lf 123709890961569) (lf 123709890961569)) (node (lf 3424585) (lf 134149814485004) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 155655) (lf 3359055) (lf 87970460336142) (lf 155655)) (node (lf 303139) (lf 7084333429808762830864) (lf 303139) (lf 303139)) (node (lf 35738356244527) (lf 954849988058759198) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709958062240) (lf 950363984375562252) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 110511187435657) (lf 878294296514854936) (lf 855777398426681386) (lf 110511187435657)) (node (lf 92919941079177) (lf 774702702684110872) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 9371729710346070769708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712016073) (lf 122606687223846) (lf 16712016073) (lf 16712016073))) (node (node (lf 6420178585566483398790) (lf 107213926907948) (lf 129753512542246) (lf 6420178585566483398790)) (node (lf 91277957943850287122137102) (lf 1144001175226662940) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 9150512897748741242926) (lf 1695823) (lf 1695823)) (node (lf 134705544077493) (lf 6272532570977943535624) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282224791) (lf 954875282128011340) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 927847081589604380) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 7600959383852160712768) (lf 1826967) (lf 1826967)) (node (lf 3227913) (lf 5460875833932270125068) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 134149948506126) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 7379562399781945344016) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216672815) (lf 783718698031890472) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990891) (lf 1004407180038225934) (lf 1990891) (lf 1990891))) (node (node (lf 10403029131) (lf 94568939094044) (lf 129754318766130) (lf 10403029131)) (node (lf 96218878664843) (lf 6715425574329711493144) (lf 96218878664843) (lf 96218878664843)) (node (lf 57729796874309) (lf 900814488306401324) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726093) (lf 14965735472) (lf 15906726093) (lf 15906726093))) (node (node (lf 44533509398537) (lf 1008913530592428078) (lf 1044928579018031146) (lf 44533509398537)) (node (lf 1071961176664227982) (lf 94561892663324) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523155985) (lf 7527136372163099492404) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880247) (lf 882793497022201864) (lf 16577880247) (lf 16577880247))) (node (node (lf 7969714099905612644488) (lf 7526956208386795044880) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1107989974220161190) (lf 954876376337989660) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272277) (lf 9371900858127027437632) (lf 15101272277) (lf 15101272277)) (node (lf 3375389) (lf 87970325856268) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 738671708118220820) (lf 11074183301)) (node (lf 96218610196615) (lf 819738698689249304) (lf 96218610196615) (lf 96218610196615)) (node (lf 1144019871287591070) (lf 1008898681950650408) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15906676901) (lf 122606553661476) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017453136398098436) (lf 123156241842204) (lf 1071984265401319528) (lf 81000834017453136398098436)) (node (lf 3288702989) (lf 954846689523875864) (lf 3288702989) (lf 3288702989)) (node (lf 8560262138234951729288) (lf 8265096202707324796972) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911055) (lf 122608297689144) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 954870335600754742) (lf 16375021616) (lf 10134659219)) (node (lf 92487031319406406334308386) (lf 954858784151683100) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1531272257522515988) (lf 7822284278442500816950) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905708437720) (lf 8560036922513145774088) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10551960965571011592206) (lf 954842291477118992) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953542169) (lf 9150341752166807830558) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 9150539936938691559502) (lf 1810635) (lf 1810635)) (node (lf 3211559) (lf 747674507715854348) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 878285499884830736) (lf 747687708834709540) (lf 1122313)) (node (lf 31339370061863) (lf 7822131139562495524888) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953567392) (lf 9371864816135868874792) (lf 12953567392) (lf 12953567392)) (node (lf 15503777959) (lf 1004393987374891044) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863553039) (lf 1008895937332641822) (lf 134151424835620) (lf 43433863553039)) (node (lf 34637904994343) (lf 9371900836136794882072) (lf 34637904994343) (lf 34637904994343)) (node (lf 12248998395249496195084) (lf 864786790262194222) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1949928) (lf 130856849883216) (lf 1949928) (lf 1949928))) (node (node (lf 810731505810817156) (lf 136350381572154) (lf 134153169780792) (lf 810731505810817156)) (node (lf 3557187621) (lf 900819985864507420) (lf 3557187621) (lf 3557187621)) (node (lf 729111) (lf 1008916274136809530) (lf 729111) (lf 729111)) (node (lf 1148555359906676926) (lf 855758700152291336) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88521357598865) (lf 7600815242275805528080) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362559517) (lf 7084333437505344225310) (lf 4362559517) (lf 4362559517)) (node (lf 1826911) (lf 116007604191240) (lf 1826911) (lf 1826911)) (node (lf 3227955) (lf 1044912086343614476) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 8560036925811680657422) (lf 1204357)) (node (lf 1351843) (lf 810727101656629264) (lf 1351843) (lf 1351843)) (node (lf 35738356211743) (lf 7379562407478526738462) (lf 35738356211743) (lf 35738356211743)) (node (lf 876647) (lf 122604942393356) (lf 876647) (lf 876647))) (node (node (lf 7379382255801213173892) (lf 878300893584719896) (lf 97867272699952) (lf 7379382255801213173892)) (node (lf 92919873962120) (lf 7822194189957278826520) (lf 92919873962120) (lf 92919873962120)) (node (lf 1630279) (lf 7600869300864496861228) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 134155385225254) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7600842271574581174406) (lf 954870334929666092) (lf 855775192826708006) (lf 7600842271574581174406)) (node (lf 131403384971431) (lf 819747494782369820) (lf 131403384971431) (lf 131403384971431)) (node (lf 100948774286038799349235726) (lf 819754092120686644) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150688575524852891828) (lf 7010402333927667777544) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 31337759285257) (lf 1144030866671910996) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638307680295) (lf 1144019866924613660) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002143725928598) (lf 9371846814931498893376) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3293453) (lf 7010402336126691033100) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1062977064938569742) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 9371810759746200797200) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691372703) (lf 7084360464600666636328) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990819) (lf 1044951121556996110) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 107214463729692) (lf 127554087092280) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 8264952076524132401176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877828) (lf 1116987273641410604) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676909) (lf 14965932080) (lf 15906676909) (lf 15906676909))) (node (node (lf 10035389090457605750792) (lf 107214463778868) (lf 1044928579018096682) (lf 10035389090457605750792)) (node (lf 35737416622097) (lf 927836086473162780) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395977) (lf 7600959377255090946100) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372063017957968363702) (lf 134151157121032) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 972865490711117960) (lf 9371630615761105649680) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 9076653868811560468630) (lf 1008922871206674460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 7822338331533634011208) (lf 15101272265) (lf 15101272265)) (node (lf 3359007) (lf 87970326118412) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 81367618945044) (lf 1006706695)) (node (lf 127005875364007) (lf 918817891967795224) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592313) (lf 7527136365566029725736) (lf 4362592313) (lf 4362592313)) (node (lf 1892455) (lf 14161281072) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 139648916504604) (lf 747687701855387684) (lf 95117487743109)) (node (lf 130303739125901) (lf 7379562404179991855128) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231115) (lf 9372062976718496792620) (lf 5302231115) (lf 5302231115)) (node (lf 16040714415) (lf 15839518776) (lf 16040714415) (lf 16040714415))) (node (node (lf 1220629) (lf 1144021519950659638) (lf 107757508788272) (lf 1220629)) (node (lf 133602945179827) (lf 819754091852234780) (lf 133602945179827) (lf 133602945179827)) (node (lf 134705007206597) (lf 7822338321638029361206) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114816755) (lf 7231889363602151653384) (lf 17114816755) (lf 17114816755))) (node (node (lf 86441664369572064459407374) (lf 6198817656675055681552) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524279119897) (lf 6715389548831227346974) (lf 66524279119897) (lf 66524279119897)) (node (lf 2056415) (lf 9372063005305799114848) (lf 2056415) (lf 2056415)) (node (lf 3162411) (lf 7010528436916257636364) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926082057) (lf 878296495001272336) (lf 90170691354660) (lf 40134926082057)) (node (lf 57728185999399) (lf 6715371531134182948888) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630403) (lf 9150593959243499175976) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004648) (lf 1004407181514620964) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 113809185431691) (lf 878301994170105896) (lf 1098976176619536420) (lf 113809185431691)) (node (lf 61027123601455) (lf 774706000279355420) (lf 61027123601455) (lf 61027123601455)) (node (lf 112713566560397) (lf 1144009971319914542) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846332147) (lf 130857723224174) (lf 16846332147) (lf 16846332147))) (node (node (lf 954862087250813060) (lf 900827140743299136) (lf 16376496184) (lf 954862087250813060)) (node (lf 3825639445) (lf 1116992771199516700) (lf 3825639445) (lf 3825639445)) (node (lf 581655) (lf 1008918473160097850) (lf 581655) (lf 581655)) (node (lf 1040481) (lf 129751499341832) (lf 1040481) (lf 1040481))) (node (node (lf 123705863954577) (lf 6420241635954756255760) (lf 123705863954577) (lf 123705863954577)) (node (lf 3959791645) (lf 6715425577628246376478) (lf 3959791645) (lf 3959791645)) (node (lf 778271) (lf 1071979315988381704) (lf 778271) (lf 778271)) (node (lf 3178809) (lf 855760899175546892) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 78069084061710) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 7084369458605781860368) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823350956063) (lf 8265006123018195828766) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 134155385012236) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399556) (lf 900827138058944536) (lf 127554087092272) (lf 7379454317793767399556)) (node (lf 127554691563656) (lf 6641611576436974796824) (lf 127554691563656) (lf 127554691563656)) (node (lf 13490512007) (lf 7379517379178834346028) (lf 13490512007) (lf 13490512007)) (node (lf 16846266603) (lf 1004410480452206634) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854093) (lf 1116999921515298860) (lf 134151559118886) (lf 26939175854093)) (node (lf 105015105872015) (lf 918826688060915740) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532684431) (lf 900818886352912436) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523817079) (lf 666607517010395144) (lf 8523817079) (lf 8523817079))) (node (node (lf 84628054252196339615170568) (lf 1144050657881211000) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93696104730989123407757334) (lf 1008916274136809500) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 9150503900445091135552) (lf 8120901717) (lf 8120901717)) (node (lf 3440913) (lf 720657313635139596) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 87970862792724) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 9150503874056812068880) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200686117023) (lf 7379517376979811090472) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258149) (lf 122606285127700) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 13086703644) (lf 104464342712382) (lf 1155085)) (node (lf 26941055131685) (lf 7084369463003828371480) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 7822320301741961707564) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 130856849883184) (lf 1957999) (lf 1957999))) (node (node (lf 88520417992841) (lf 1116991674574110772) (lf 8560172049193664806954) (lf 88520417992841)) (node (lf 11215908654132681343016) (lf 1144008871808172060) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 696403) (lf 9372062981116543303732) (lf 696403) (lf 696403)) (node (lf 66528440295481) (lf 738665109437841416) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10671579283) (lf 783705503086903312) (lf 10671579283) (lf 10671579283)) (node (lf 66524279136309) (lf 1144037459110920220) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564270233) (lf 9371954905720602493000) (lf 14564270233) (lf 14564270233)) (node (lf 3490079) (lf 6272631652368769122316) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 855765297222058004) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 1143997876691763224) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592305) (lf 9371810772940340330536) (lf 4362592305) (lf 4362592305)) (node (lf 16040927463) (lf 14161281080) (lf 16040927463) (lf 16040927463))) (node (node (lf 918813498284261508) (lf 819744752982736926) (lf 765702099828031524) (lf 918813498284261508)) (node (lf 1062944631225090188) (lf 8265006119719660945432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772278987) (lf 7379508373079091216430) (lf 15772278987) (lf 15772278987)) (node (lf 140203773452463) (lf 104459175329854) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801187861) (lf 109964249595962) (lf 15838347312) (lf 46732801187861)) (node (lf 1089971177462849698) (lf 918833285130780700) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 9003002018649834406084) (lf 900825483422728250) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800687) (lf 855758700152225800) (lf 8523800687) (lf 8523800687))) (node (node (lf 88521357582479) (lf 7526983229984559317008) (lf 88521357582479) (lf 88521357582479)) (node (lf 66524279021593) (lf 7600833264370896437278) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728667) (lf 122606285029384) (lf 1728667) (lf 1728667)) (node (lf 3326251) (lf 1062942979943383052) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92918464454791) (lf 89619861815312) (lf 134151425753124) (lf 92918464454791)) (node (lf 57727649128485) (lf 7527028270378879615000) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681079912863791333380) (lf 6715398563727063498796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257833) (lf 129757338697764) (lf 15638257833) (lf 15638257833))) (node (node (lf 113811198713999) (lf 900827139132686376) (lf 134151424901156) (lf 113811198713999)) (node (lf 61026049810471) (lf 86865311154204) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 7822284274044454305838) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315699) (lf 6272523563778688778248) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691241495) (lf 1008913531800387648) (lf 1044939574134571070) (lf 3691241495)) (node (lf 134702322573477) (lf 112155286781980) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827033) (lf 1117005965339246650) (lf 1827033) (lf 1827033)) (node (lf 991329) (lf 855758701360300040) (lf 991329) (lf 991329))) (node (node (lf 123708011454617) (lf 7084324422609508073488) (lf 123708011454617) (lf 123708011454617)) (node (lf 532525) (lf 819741997492781086) (lf 532525) (lf 532525)) (node (lf 1826975) (lf 116009215295500) (lf 1826975) (lf 1826975)) (node (lf 3547567) (lf 882782498147827724) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3473751) (lf 129751901929486) (lf 1335435)) (node (lf 99517413531813) (lf 954842291477364752) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576082975) (lf 9150512888952648220702) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925351) (lf 1004396184921784334) (lf 1925351) (lf 1925351))) (node (node (lf 2885804043) (lf 1144021517937393688) (lf 97867272749106) (lf 2885804043)) (node (lf 90068884532267570048622626) (lf 7379481339386699038744) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1646665) (lf 8264961094718503436332) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 1071979318270083114) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398543) (lf 95668450836526) (lf 93462246850602) (lf 44533509398543)) (node (lf 855780147877691534) (lf 1144006672784883740) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1071978770998018190) (lf 1008905279020417076) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17114800375) (lf 87970057420808) (lf 17114800375) (lf 17114800375))) (node (node (lf 88520954929289) (lf 6420151563962208682000) (lf 88520954929289) (lf 88520954929289)) (node (lf 100617327796375) (lf 954875276826345500) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288921) (lf 9150512907644345892928) (lf 6510288921) (lf 6510288921)) (node (lf 3408153) (lf 666609716033650700) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221568645) (lf 3211631) (lf 738671705970737172) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 756688302966538264) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140200551768223) (lf 864783491727310888) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638241477) (lf 122605479067668) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217805837) (lf 112163272884252) (lf 15839002704) (lf 42334217805837)) (node (lf 24741897609229) (lf 864774695634288664) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906121) (lf 8265060173910305767468) (lf 128107668906121) (lf 128107668906121)) (node (lf 17114718443) (lf 1004410480989077554) (lf 17114718443) (lf 17114718443))) (node (node (lf 87970662170764) (lf 107214597996598) (lf 107756703383600) (lf 87970662170764)) (node (lf 11215908654132547092496) (lf 864786790262095900) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728659) (lf 1116992771199549494) (lf 1728659) (lf 1728659)) (node (lf 136905775554793) (lf 747672308155727880) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1946378261) (lf 864770297587531792) (lf 1946378261) (lf 1946378261)) (node (lf 31339772715033) (lf 7379454321087469649950) (lf 31339772715033) (lf 31339772715033)) (node (lf 614427) (lf 9150539935839179931724) (lf 614427) (lf 614427)) (node (lf 3227941) (lf 1062939681408450572) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 1098982772615659540) (lf 13355835527)) (node (lf 26940786663461) (lf 711652307900809240) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362543153) (lf 8265042157312772997160) (lf 4362543153) (lf 4362543153)) (node (lf 16577847527) (lf 127558315409512) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891648401540) (lf 878307491057238046) (lf 855774093315014692) (lf 918828891648401540)) (node (lf 26941189349415) (lf 9150485864056349065240) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388921869) (lf 7084369475098456277038) (lf 44535388921869) (lf 44535388921869)) (node (lf 15973843176) (lf 1071979319612260414) (lf 15973843176) (lf 15973843176))) (node (node (lf 99516071190661) (lf 116559171977274) (lf 134152364425266) (lf 99516071190661)) (node (lf 1482805) (lf 1116991671687872540) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 1008911876090232890) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204578824383) (lf 129751499276296) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8191210140627843104918) (lf 6715371526736136437776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341811) (lf 9371720695450234617886) (lf 4228341811) (lf 4228341811)) (node (lf 9224371956932425629850) (lf 122604673695752) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244337) (lf 76969572433932) (lf 3244337) (lf 3244337)))) (node (node (node (lf 84122371432581) (lf 918841536031588368) (lf 1044926383753330726) (lf 84122371432581)) (node (lf 31339370061833) (lf 9371702677753190219800) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377215173) (lf 7600842279266732589100) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241481) (lf 1004400584578973734) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911367) (lf 810742501865848876) (lf 91263223595046) (lf 96217938911367)) (node (lf 61027123585063) (lf 927828389891653660) (lf 61027123585063) (lf 61027123585063)) (node (lf 1062962225558880396) (lf 9150485876150976970798) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 134706483601589) (lf 7231754255613330292744) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12282175639) (lf 918844288233209928) (lf 12282175639) (lf 12282175639)) (node (lf 134152566751396) (lf 136347495383068) (lf 134152566751396) (lf 134152566751396)) (node (lf 1728711) (lf 1117015860944044090) (lf 1728711) (lf 1728711)) (node (lf 3187075) (lf 129751499538440) (lf 3187075) (lf 3187075))) (node (node (lf 1008911880453079192) (lf 8264916043329066860560) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 368669) (lf 9371765731446508404766) (lf 368669) (lf 368669)) (node (lf 123709958095064) (lf 1004396184787566604) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457353) (lf 134156257427468) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p32450 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ea8e0cf7f2482480c10f91c1013200744fb91bf1e8a3d44105825d041e0b447809227240627dc7a8820b247609747ad87c50f8e1dfc3c087db0fa247ec15083e10d263ddc7c0831d1ed63c4c22c923ca48302644fb91bf1ea2082c91d920304ba3d6c30782a10f9e1dfc7b5920b8fb647da8e0cf6b2406470410f89f7237e3d448fe920b1eca0f8c669520ba406470410f801d13ee46fc7a28f5104160974107920b06aa0e1c11f91d7a3ae1f12913c23f070e0d52905c09913ee46fc7a8820b2476183c15087cf23af1dfc3ed91d6a3db097419b8f5aa3af48ec9059202a38327dc8df89f71ea248ec8fe8c751eb6470492349f79eb63dac22c922724763d6c10791ed1eee27dc7a2830b23ae02a40578f01027a3c4c08b89ef05e23e0434f82aca3af47b47bb89f71e8a0c2c9018289244e083c92049f7a3ae3dac4fb92158716491a4fbd1ed1eee489c91d8f5b242a02a40578f01027a3c4c08b82e913de27dc21689f2a42b08248f68f771ed648ec901825d1eb6485416e83111e26481c91c5215a44e083c15551eda3da1dfc3e292271ed648ec901825d1eb6490c05480af1e0204f4789811705da27bc91b8f4505124852921d1ed0efe1f149219227041e0ac2923cf65248b0ddc7c152439ed6480c12e8f5b0d321a7c7c086e305de0a247a28209071a195411f51eda44e48ec901825d1eb6083c3ed9243066e0b7417791eca48748ec901825d1eb602a40578f011e260bb491ec1170669475e913820f23ae490c3208237008627c4188923d1eed27c6780923b23fa3d6c789813d022e27c291ed20324860a247a291d705ba3dac91d825d1eb6115491e5243a3ae480c14a9215861e1b9a8ebd2272406083c8eb8f4505124854920c2af0d3248fe34f86e2a42b489c90a523d866e481491b523985ba48dc0298f772472090290ac00d2429475e91d91fd1eb6083c8eb8c74871f082416e823f04820e3c0298f7706223c4a91dc2b51eb6083c16382b923c73c047a88f7f0152478a91cc65506263e0291bc2dd04120e3411f823d0caa014c7c083151e2548d602184f701b948ce35085de867b481419e523188da123627b848ca45f13cc27685de8f4b214c3f247858f0a1e92916c5d90a0148ae3f388470fa5480e9018f82a45311b4246521f80c6163a901d21f2406489e1668f7ea44b017412b522390aa1f72910cf811e2602bc8c95203a43e192c10792030465487e32591fd1eb6083c7a8820b243e4884118823306f60ddc0218f171ed63d94780845907c647aa910cf7f1ea2192c107922107c63d941bb91df001e08d2910c2d11e02487c7a8820b23fa3d6c910837b1e2e3dac22c91eaa43f3d447ad91bf05c6487c02e8f12a4430b447808f510416192c8fe8f5b041e08d400580471e2e487c22e91eaa43f3d447ad820f05ba46fc17282570cc63e0290ed1d91f05486e14486e8a433214c3e25217841e012c32682348f931e0c3e45215841e08dc3238f7ea3fb47f4909cf6506c23daa2a6c54d0aaa163c262866188de017c28b8661093948463e7920f8efe48363ed8336a41709748fb8f5aa3f747ec7ad52099ea23d6c8df82e107323dda8f9d1f31eed47f68fe8f1702960d7c10791df1f05481e19b92058f8a214c3ed5203801a083c8f18f7ea4031bc438551ff88ba0cda8fec36f1ed547ee8fa91f99e020b447bf51f788be0cda8fac09d05760a728ecc20f23b147ce22a8336a3e31f1c8f7c8550fa147b6157869f1f0147ae0e0809d0582100414e83490fe547a61a4878aa3cf11b4025864d09114796236804b0c9a122a8f1c69905610d2642987ce800f001c1a445058afa0eb227fc5050b8e13fa8f0c4d50a011e3e414878ea3bf1bc41ad51dd87163daa8edc8470f7d476632586f106b6003c11b51d785d20bac7898f81015e1a7c15751d58bc2169c30051d38416014c17a8240a3a31e54087c85b0f5d04360868015021d1c3e37883770e1d473e1e983bd07aa29ba8e4c3c107ae2ada8b4d1c909561ce48b44f4d80a2194c1204f3da39e3cf47a482e71e99473e8e78f4305c23cfa8e7c2f305be3d5a8e6c0b30bbd472e378863d0e11472639c8f729e0f47247838f4d05c63c3a783c2ed05c23c1a8e4cf571e120be47a451c7815e1a6415951c58cc61a5436d51c38be21d8c2ec8518a3830ae41f18c788fff21143ff51bf9e8a3d6c16f8f50a37b17c429c85a70b1d46ee2f885b10c0546e62f884d10a3546762f9919c9d573ab4755858e9c0f381c704858ea36f0d7431382b2a36b1bd410a839d06b946ce8c581e5037306e401344cb892a125c12d44c5899615e426251b188da1554324848ca35f1a7434d85dea35b16dc0d651ab905a46a642b8812a34f15143d5c1c3102a213c3d551a5899e139a3aec5f50b1e1d742ef51a383ee2be28d0c5af0be2466c2e385fea33f058c0d5519d8926147a8cdc4930be2146a8ccc5f10bc617fa8cbc6f706b5465679f8f5504de3d728c9c69f056546460cc918f8f5e216c3ce41af8f6e20cc43141a5835e15f40d2518d8ca21a4c35e518b830206dc0f251898636096a689c34307292af604584c6927324e449b86328ac314dc2b0854687630ec46898d4b076a34aa1d8cad9157a0ec45584d13878e0eec689518782ee07228c2c0a70156177a8c1c20b05f60f8414f5181840e086a8bfc04101ad) (ReplayFast.packedGroup 6 0xe643bf91ed13ee037c90782b31e263d4404f87c705423df47c051eda41a3ddc3f792030f76214c3e780071e72081c1858319062e47b47a8520f80ba3e0c14b82528fdf1fbc7ad520d9ed63d6c22a8215241e0b749068f51061a3c4c90a921d9e02486c7bf52159ed6001c79c8f5b04e6485290dc69901520b3c158520da41e0b747b58f5b08aa001c79c8273056e4832907cf6b1eb611540038f3904e648247a882b705c24832904cf6b1eb611540038f3904e648249088f13241e02a47809215858a045c901920b0669483e7b580071e723d6c1398215241d48467b580071e723d6c1398215015e483e15582b5241b20e4901520ba4461ef2904cf5b042a0bbc17692209f0719747c152039ed6001c79c8f5b04e60db42464f7d8c16183c7bf8f6b000e3ce47ad82730dba3df48fec7390cdd1fce05885de81bf08543f940db81b6003406f51fb8b7206aa7c1c05d04b53c5e7b580071e720dc478b8f8323f308548fd483f8d2620fa8f6cf811e261f1e34982fd013e0a82246c0071e72081c246460980a60bd410387c704821824307821923da47e23e3c2070f8a1f1c42988550f761f4410c860b23f1123610b8f83091a3dfa8e1c5790af6470a8fdc14b06f2477a8fcc09f05ea0a8241fc2f70caa20fa8f9c5e10ab546de10a839906ba46dc310801504b547b61a487baa3c7002c08347f990521fe227cd2190f7513c627884f90bbd475e6178c2d07ce2c328d8c4f50bbd462632c8632a307081c15b809f053a1f4c42387bf04391e0e171809f0f05379e3aa844293ef085430f862704b6005c1ae49f18d26460a41cc7bd24460cda3bfc21505ba1dfc3f9c015003a096c310835c8eff0b7410a87f304b6005c02e835d1e26189c171877e8fe70b7430f866305663e041728f508fdf08540038f39056a0b1415b91e2891b190c0038f39005200dc01a80311ef63c5c780846d0aaa12323f2c09b022e03023c1c207056e0a723bfc2b31ea11d362d4858e8dd73d6c1398f6a8a9b1aa4319440186c63daa1edc06304b10a6e02491b0800f3d6c901825d247627dc7a8820b1ed60a6c1ed8459000e3ddc1f0921123f5001e14d91f91eb6480c7b5845907b627dc7a8923b04ba027490883db24060a6c10f800713ee3d44105923b041e489c1508f650d260e641aa83571f02005c310831904b50f6e4fb8f51231248247b283e30e9a27dc8c492091eca001c7a88f5b05c23ddc1d183a1070e0b8c78982e51f02480c14d821f04460a247b5820b247609748fe8de71bd21bac30983471efe1f94168877f1e021fbc3f983db08021cc40e08f831e2e153438946eb8e9a27dc8c492091eca0e1c901829b043e088c7b58f51041648ec12e91fd10720b44780809d05461f3c3e9877f0f061fbc3f383db068e1cc4375870b1f0520e6901921b000d1d367ad845f1ed50a6e00389f71ea248ec8fe820f23ae1a4c7bf8f810c8e1d3411b804313e20c6c63a829b19151d368eb89f71ea23d6c3a6829b23d91d367ad8f6b08b2001c8eb860f0c16480c1448f7d1ed648ec12e8f5b066e1f7c3c18739107219ba3a2c7450af61d328ebd1d7248a47ca8c4c00713ee3d447ad820f231147ce8eb8f5b13ee3d447b283e323e647b617091ed1eed47ce9018f5b1ed611644fb8f51041648ec12e9211053d47b69018007051227dc7a88f5b041e0b7417282e31f023c4c331805d04b60e8c374923b120e001c3319203044e0a247be8f6b041e1a543198739195e1bf43a251d793ee3d4491d91fd243a3d941f18c8aa3130b941718f811e26198c02e9188a383141c084478184160f8422891ea800f480c12e8f6b1e8a1e047bb838d1eb611544fb8f51041646fc003823f0f8a1dfc91d920c907f082c3e287cf04821e3600282a08f03001c7b589f7237e3d147a8820b2476480c12e878d1f021a4c8eb823f0482474c1c380051e260a843e787d10efe1e043ed883f2382113479481d9088a1d5435d478da4060a5436e8f7e8c2321543c640079ed63d140038611070e0e2c7b29203043e083c1ab86f11f05470690189f7237e48ec8f64611a4063d147b589f7237e3d44105923b04ba3d6c3088005047a1f143bf920a8c23480c003821f1e8a19547c0860f1ed627dc8df8f51041648ec12e8f5b05421f3c3e8877f0f021f6c3e3823d009a014c78991f30c2227dc8df923b240609748fe8f5b063a334422f833519aa044c2178106800f3d1432a8f810c1e480c7b589f7237e3d44105923b04ba47f47ad80070086089478089f118ea027418e82a11eee1f3c22a920e800f47049018f450c1e3dac4fb91bf1ea2082c91d825d1eb6116400382a1000a481c11e4007a382083c90182950c8208dc7a289f7237e3d44105825d0fa21e043e3823d000a001c92351c19ed6083c90182950c8208dc90a8f448c23003410791c124060a5432082370c22491a8eecf81063a3c4a308c09913ee46fc7a8820b247618443e387810fa20f8c14e46118132001c4fb91bf23b9001e4fb91bf1e8a3d44105923b240609748fe860f0c220a843e887d30f021e0c7b587c70fce001a8e0c9f7237e3d147a8820b240609748fe91c11eca489c3e887d30f021e0c3e387e7248218447b580078716001c11e524193ee46fc8e08f65244e1f443c087c723bb3d147a8820b240609748ee823ea44f27dc7a8820b07c6)) (q (ReplayFast.packedGroup 6 0xaca156c21305590ac610982b0855f084c157451d8be6147228cc5f30a31147e2f9851e8a4317cc290476b8bea1daa3b1c5f50ec51d9e2fa87669e73001c79c445f88be3d921adc21506b50d7610a835c86b308541ac4355842a0d521abc21506ad078e2fb81e283bb17dc0ee41df8bee077a0f0c5f703c11d962fa87648ed317d43b452618b5e498292ac72524a94ba62d79198a31717dc8c552e782f2069a972c7510e9e1b1478b92450e894b8e0c3843903cb17dc0f252e188064af296fc1c70b7e143a96ec1750fa3167c2f4819924be1f4296dc4d10a0149660b99258a5b31a1c3a152d78072023296ac175072d3df63948f7ca5a7178493a52d18e3e1d1c3a592cf8df63c5a966c71f012d4b2e0c383a8a5930efc0ba91bea4c317c493046078be216d430352c78e3e1d2a8eac491234a12c48ea8802a58b05fc0d552c38e3e1d1c3a586fd1e2d4b062d28546994b0fcc65252bf89a2178c27d528382c64a0a95ec5ef02e607223fec52925551fde42787fc8f5b1fdc3d652bb80de27e295cc6b70cd61b9a95bc523197d4ad621f92968fcf211c3f352b38e461d2a302c5f103de1812958c5f50d961d8c3b385890e56110407b851ea55f11d425a47bf8bee10f43df52ad8bee1b2c07a87630b12147a2a2c5370a8917fe2f885fea557124425952a9900e1e52953c5b90e8d4a96107837ea5471c7c3a352a18f661fac1cb529f84be424294ec08702814a6e0348198a30f17bc2149186a4b717bc2129186a437124c92d479b8fee1e6a403c85b100d066e109921a8323066c2b38190a533109c9454f3d80de3cf2301c5f103d6180a94bc5f5252d15962b38565072d155e29c85568f9f14e43e752978d9a1d9a94ac57d0b1a1d1a949c7210ce61d0a884d0fb20120bf488452918bea1c7c3b2528f8e460eb2946cf572202098c86f526f8b3249ba8cad105050a4652945c23b072d4a2643087d9908a1f622adc5390ab5151e29b81530a8d4a1e0ae83810dfe1c1c319415d82ca057401343a78176070a1d2c3a50b1a0e9a942c15302e646fa941c17f0b5a06a2940c5370a8d49fe2f88602a41f172c2e1920ea4fb021c8d6527b8be2181203fc07f00ea009a93cc53708ea150a3f4c85b0fd1180e2d986028da71b4c1ca5277814a009a40dc85b103615ca1cac7250e5218ca1a0c341072949d62f885af0bfd49ce430880d908a2032938c06b033149be0a98194a4db17c43034d138e320edc689526b878649a60a991be8ab7058c2ad52678e461d1a932c06b0325498e2cd85350bf547ce29c91f28f731fdc3dc52618bc618023f5c84f0fd5497e41787a1909e1e8292ec7210e3a18ca92dc6cb0a3148de2fa843703be17743b252278bd206d42fd882b10b605cc20f92268f5f48dc3d752598b3e17a40da92490391495e3a8874f0c65495629e874f0df1494e2f4852f0bf5494629c85e50ab5493e29c855a8aaf11ec2ab524d8a72155a925c14b06a949268c78194812f17d421f86cd0ed1025604a800b012d3c5e33e8f16a48f1b4c36b8632a48b1bf43818632a4871d2c31e8710a4831afc91dc6c50c6548e62dc81a8a46f216c41552278f5e0722911c5f7085e483e0c381de9bcf16e46f34c258bc2483a584cb0907e63092904c5f1241146fe2cc8537237d4886391921d8b6a1a1c3a5521b8d320aba42cc85b10b1485634386e8a42704540e1521183320dbc0c9520f8be216ac2ff520d8d0e1b9a904c5ab0bc2180a901c493099147b605d806b1de9477625a88139026475642b87fa902b213c40a51bf8a8e06547c0c81310ae1e7a7bec6570ec53c5e38f85f50ce618cc3a886bf0ec5379e0bf81a8906714e438091af0c651ede41987b68f53215c3d4483f8f5e216c3d3483d8be2475241cc71f106f1c143f7c5ab0e8d1f462cf85fa843700dc10d47cf8bca11ec2ac47c58cce19942c747bf8e561d921edc2110cce0f6a1c7c0071e723d6c1c782b7058a3d447bf8f01091b084c90d4455855218ca1c7c78d1eb60e3c7bb82dd000e3ce47b5827308aa20e4246478d88be484a3bfc0a901a91bae3e888550fba0cea1c7c38f0803001c3758f38871f117c7b280071e72081c1c78f4506160c6418b8f5b1ea23e0478982b70f8e1f4c42387bf0efd0e3e22f8f65000e3ce43c68401071e3d440038f39091a18243dd8f1310a60c7441f8f808f1b0e3c7a880071e720adc7ad438f88be3d940038f3904260c4c7ad8f810caa0e3c3e288530f761e34162921c8f1b117c7b280071e721dfe200848c88bf001c79c82071ed63d6c13987ef24061eec42987c50efe3d1422f878d1eee1f3c7a8831124723c4a3e7c78d1eee117c3bf8f451e2e1fbc90187bb10a63dac0038f391eb609cc41f860923b91e3622f82dd0efe3d143f792030f76214c3e787c51ed6001c79c8f5b04e6081c1c69237047e08f47a8860f0f19117e3bf87ef24063dac0038f391eb609cc22f91bf0f7a21543ee91f688bf117c789877f1e8a1fbc90187bb10a620f43e28f6b000e3ce47ad8273042a081c90480af1eee0acc8c986911f020bac32a9211047e1aec22683871bcd117e3bf8f451e2e1fbc90187bb10a61f147b580071e723d6c1398215040e0ba430480531ea2090432a8f81232602a4780845f24291dfe3f792030f7a215441b87bb10a61f3c7ad8215000e3ce4103920d1eee) (ReplayFast.packedGroup 6 0x2cba666d4111999504e3258708999b33343b68ccaa8231ddc3b78ccea81f03a40e3540d9522502e3bb8a928943128439e54098806118aa03c06d025d4fb621593eca80b1c7c90e54038d961462a00c10f105621029ffc5790a311a163428744a4871cac9fb924325454ff69c28a86a7f74af40e681b501c631e29fcd3ef270a31e465484350db21da29fbc723254610c43a587650ed21c0c9fac65724ad4fce1268026a7e31d943b492a30e961d443a786570c7a18ca9f7c42527db038c0e653eba4ae1d8a9f4c1b527cf107c0e553e5848a0a429f1c22705214f8632186950c654e0e07293830a214f7e346874aa7bb039409553db81ca071a9ecc43124ae1d929bbc1b526ed4f5e4da81ed15dd4f569ea8a8f0b3e331a9eac5990b262a429e9c82d164646a49b653d180d247aa9e7c59508ea14c49e046d58daa1b4431953cd8c8a12229e5c47502ae21329e4c5b323314ee63b187650d6e100c9dc8512a78f06c48c3456d8f7215b40e353c5836207229e1c49d0b1d4f062a184eba64a13aa9dfd1a5264a150a9dec0bb08ea3eb29ddc82310014ee640787b903954e1e9c381c6a76f11d47fb53b58c421c2a9d9c64909094ec634584c8a75f029406a53ad892614629d5c6cb0ec54ea62678822a74f011424353a58b724e7c9d1c58d03514e862ed8500a5f7124497d539f8b724e76344874aa737122c322850081ff03e407f8026a6cb12449b253998f5e17ea9cbc08503494e5638f8762a72702140d653918af2162c0d5538f8d16131414b80490c9b1934914538d86fa472c1c2538b901a20c29c4c545235220b42fd53878ade143a9c2c41b036a4bb29c1c5bf038d4e0602c8290a6ff1ea40e1525fa4be4baa9bec175078649ba9bdc43d03bd4de623984e6a3bb11d48ee8544a6ef108c95e53758f424d0a9b9c58d03bd4dc63448744a6df1244072936f26854c0e9819280a6df1fdc259536d82aa4a029b5c473029e15629b4c56f0331092e125872d0cd14d9e02a808ea6cb03947a65363811e005c0b353618e0a1d1a9afc7650ec6100c35b81cd0a224d7640687b4a6b700fc01c84fea6b313ec022848aa6af3e040c8535588724c029a9c727069e1be22b9c5730ffe12ca9a8c175078646fa9a7c633269b135c3608518a69700ec0475349803a059a9a3c6210e114d1625a88139026150a0a6c18302994d0e3d9880b1e994d061ca8762a67f124c28d533d82ea0f0c0cc533b8922143a99cc03f090d4cde3218748a66b162c28d5333814a03728d1c18923454cae9958810a66316c42ff532f8af217fa3d5c1530f564b02996c1730362071a995c10f038d20fe0d881c3107e071a994d2730a194c9e23a854509ca4c964028816a647060401353218b5e49b298fc06703254c760a590a2829b0d340a6531b8c921222958d2b10bf54c6626885188e271244289470d8e26186438653178b6249b298ad18124160cfa989c5bf0a1d4c460c0814ca61f204c258530d90362042985c66304b54b7e0a9926f08ea4b7a984c72b0ec94c1e34584c4a60b16940a992c126073e040c95301848a0eb297fc0a901b94bf62f085a70bfd4bee267850ca5f30dd414483aaa5ef19ac14b52f5a49a493c0b28488a5e74bbc92652f18b121d2a977c04909114b7e7c08544a5bb09141d252b1905a4ab68d49280a53316243a452638b62466291ac63f0909489e1138225245147d624984c0a3d70efc96e51c9807600fc2ac51b5831246ce02d858e994b120c9264b29994a2ca28d3c6430c8a1d0c2c484c0a347060c013518389ca1434403880090671bec4194f4d8bd64b7a42dc5b92585215e95692b090ab0b8c8c1485385a248d2105c20b23d5213e2fb91b2909b14dc8d348478e364a62422c59f244d1e061708780908700748da48418bd2498a10dc639043520ee1e991c8905309c47a64477841647d21a3c5ad233d08f60f591a2839717bc0e54209841208f2106c20d068d0d2e106834a868b08341a242418412090211fc209047d0a8610582a0853b082c14e42a384160a8a14fc20b053d0a9610582a488d711ac23b447988d611e210cc20704310876103821c8a1f17ac28745438a6e150a0e7c5ef039d071e2f781c6839b17bc0e6475b8bda1d6a28ac5eb0a29144e2f585128a1b17ac28645118bd6144210bc207042d1e1e42387868f7b21543de4805908a20123ccc8450f312076427881c904f213c426481f90ae207a401c8571005208e42d88228feb1fd442148258fea20ea3c9c8290f251e2641487888fe321043f8479190a61e422e0c8270b81208e41185c0903f20942e04573903e15ca410c8210ae5207640e85728487082412152ed82ee07262f781c8a5d7167c2fdc5e90bf5155e2d485e50aad3df62fa8f7ca56716e4959524b83f249ea912c21524953e0e1088f828f8f082c3e351df842248928e3c213238d1c3e325870ea3b308548ef519786ee4762265c2110995464e10a91969ecb084c8c94237841e08da11ac20f046912162368484891711b424546f98a7a1be20a6c53f029908c610782308467083c119422f841e08ba12cc21104b1096e108825a8557084c15546018be2180212bc21104ad0956108825484a70844129455f8a72157a2acc5390ab1157629c855c89b711c426d448788da121a244c46d0911146e2f9851a893b11bc24e42b38426))) (q (q (ReplayFast.packedGroup 6 0x51be3d880bb26fd51b637886430e1551a62d385e1249a51a49275465829e5192a35d24f249a052ca34c04902cd519e1248668a8cb1b343b487670af61ca42e48559249e192492b54638016035aa30c7c504b5517e05d85310255517626c8026a8b7147c28e858b0bb607923e7c5a90f9d516602080450ab14ca635c8491099e4ca43ad41b98d920c8a0c2c18103c607840c281b881030e543b44077810201dc01354578dd21b9c3579240a8ab029408554538d96134437385190cee1a042c493ea8da71d943698766894714d425154518d961b9aa27c671289b20943e1544b8d161b9a983d08f07c6420281ac089260d40c681a8369206140d681a837320d906060db818103bd51263b68bb6a62306dc9884d13883605dc68981b50fda1edc0e754478b261ec408787a9235220ac0e1854509c617eaa22c0a9288700e406b4511899e1442a12cd13284a4e12a20c155237d4ec62d793b0a6470614991543f82a616640d89248a87b165c2d08adca8771db452b543982ea05cc57a5437886603cc0f15433a86618042bd857d246d50d616d91c705a550ce2e585c9086e4dcca18c4370ec950be36686e0a85b178c93d45738bd612442b9542b83624af2689c1771a2529060aa8a40a84b1edc3f6542181d2507ea1281cea78311d49e0503186ce40c2689c41b1a2549260bb924925d944ae3b687771b01435e20e842918153ee6675877319dd3ede7db82c3057a0b247e44fb79f6e3ee416090d69f6f0ae41638fb690973fb4160912a894b011c32582368943109420c84271819065e29b84a1102220648d4881b0f0a212c0cb84a50e79502e69e87731a8121460b99249257915860249228894701ac3e844a18a6e15842a284a3032e1e743c2881b10a21282251c4a30956206c424873ca7fb05dc0ba8a688cb3196c32c858ea7f3200c27453bf89d24c9494053518bee17d42254d5188ea1512670c4290856338238bc7170e323542995c475277d4aee04f82e30539484e167819aa3df2b343b68aca8e2747bc3ee45e99f123c0c0909000876b1c4c1da85e899571a1c90e87450b121c0c2648c95a7ae130254ac6cd0ed106560a881948bd30fcc65543b58e260ed42f449f58eda2a52436c6cb263117a61f98a86876b2ca42f481f103f21c4c59483b510da27d464a876d17b932565948b318b324caa4fac59902a616c43919199243a1d2c3358689161227d44e88bd517a601a429891dc93eb16640a981730f5a4aec981486d8bda16640a9853710da16c4940881113ea2f3c4e881750e364b24981881b1612019c035848f27622f4a4fac1530b324a04408810f0f5a4f1c4f9486d82a621b49a88bdc90db054c0b987ad166246fa1dac3b513ea4fe44368bdf11a62354909486d8f5a21b24fad41f0f5627d21dad3fd27f216c41da8c9517be234c46a92c2992b1eb44fa43b582a60ed45e78a4117990ed60a98173192a0ed29fec15327fa4d469a88bcea7fb49ac3d589f2a4d705cc935416f87ae01a40c8416b82de003c0b54a8387862f3a2f4c713150617a29eac5b50d0e1302541c76f15dd29060ba94208bd34f543898b2914822a4454a940b1116222429b871f150e06cc1fe8a83258648742bc8a8925ca10dc52d85e908624ff454245e98bd21ec4087881f105613342fd852928062a32972c71f0eca4b943b454238862118a520cb290e264f54a1181fd148250a621b8462a84f197412d43b5876a46faa11c1ed2656507e1f98bd0a65706c40a992811022043c970d2e108c5490e8c79384a4271cac21887650e9e16c4921486f8b62499a3d6c173036216640a993032502204440c810f0f5a484c0e3486d940205cc0d8859902a616c439187470e9618f498192811022206408787ad257a071c52081c3080604543b2876910da21bc9fa53278b2a4c9a64ac59902a61c7c64a928093eb0fcc4fa47ab82e606c43d592c1260a045499553f987e632ba64ac811021e0fcc5e88c9513ea06c40b981c701ca4fe29fdc04301a9328e1e18cca992702bc0134b3193e60f0c50043b599260ed46514aef87e632b2520c3f319611c4e594871303f207c45208aef16612c9e36786e695df2bbc4da941f166a508c5928b270eda2cdc218872b0eca1da42e486b70d9a1b2c93a8b21165e2cac20f80e30a5612449fd9425a6ba144aa11c59915de26d45938719078605cc20d93850f66209c3d087eb0e7a4cf494d83970cd6019c58482390529507e2cc85b123322cb4a0f8b250e4648743a58b2b0cd601ac23a85312689507e2cc853702e6507c591815528430ed48df541f8b62466459681730bde22a445392c3166e1c6c2148b2726ee06d43d887b30f6e207c40e8863099a133c247875b165e1adc28c541d8a32506e2e385fea83310b42314195876a065294dc3d72535505e3f4879ca82b1b3c28e5411a4821d8a9fdc17327f54f5e01f9228a7a711c42ef4713a7aa2ca45208b330e264f5c9e9877716694f4e218872b0ed21b2c59788a9114e1d943a792411662501478b8b2b0e8a14a438193d30bf51c4e5998b3114824f543bb8b350e264f5e3b78b368e272c9438f941127ae2bbc04b843716421da435b86cb165e14b407385fb243a20ac59588070e255046593871f0bd214dc45488a7036a4e143d8810f2352207c415936d099a17ec591921d25862cac2bc85292806) (ReplayFast.packedGroup 6 0x115c3f086b70be617dc1928321014a017463981088fc3115c7348e6b18b20c5c70d809f056a17c42fb87e121d9316615a84571cd60b742fa85f10bee399c32a8445070e08fc90c87db06721f860898e0688af39ac62c8e690bea17c42fb84471cde0b8422b87e10ede33e262cc44d1cd20ad42f985f71cd60b5436e8e790d260b9462c810d18b7386c04f8713023e39ca62cc2e50d260ad42f985f7022603243898335000a027c3ef8e1b0f92044402e8e6718a3195412047e18be617d42f887e101a234346848c671a091f862f985f7021a386c17185f30bea17dc5f68d0901ca28321eec59d1cea37fc7348dfb056a0d7c2f985f70fc231440c68c59089a39b462d810d1c3639ac17183dc98b7161c2bb80d103e649f40d681a91cd6021409981631c3639cc9d382e31ce2129c6154c599cea39a42c185f10bee15dc7238201027204d47358dd9052e39cc2648e1b05c612b46154c519c8e17c42fb8c5903fa04e414b47e18b3a37ec73b8c510be217dc3f093e505220a5c10882490072391c09c81fd03420e141be86430de20d7400e802501ae1aae35586328fc3113473582dd1cea0ad41af8e6d18b206341eec7390fc20f7262cce750be6160c2f885f70aee391c0fe80d1027239cc2648dd9095a317c62d852518b131462ce8dfb1cd639b422c8c51052e384c7014e9d814a0422709c0850be217dc703c2011c8d31462f985f10bee314c6288e47040203446338c4e8fc30cdc3f887e09c0717c42fb81ff1c8d37fe2ce8dfb059e39da637c5f30bea31ba639c1351c8d31be34f86630db531ae2f985f50d3e195c36d4c678a4a39ca2cec59d059a0b2c7094c61815e3d925e2c65520a116762ce8bc51bfe52fc10f82b50be6160c2c285f50be2161c2fb857718ce113463081fd022604dc70082d91be6027c1718713066a183c34987df0fb638543e4834923a60a746fe83e1238a0c647034c61843e52fc2ce8bc518ce07cc6308e0e98d331cc3b78c6e98c317cc16c89e70d623194296853318c131962f985f118d2149c63249e78d62279a633c5f30be217dc0ff8201010e38147078e0108b2314c628852918992f162ce821f1c2e37446ff85870aee0ddc1bd81ab1c0a380c6fa818f07c629c24f6c1ab03fd1676168859d1d6927ae41594c88b3b52fc761859d13d6087c3b785f30bea31ac4f680d1026a319c2928e2c93d7167476182d1297e087c2f889eb026a38ca2cecec31d3a087c5e294c70b3a1dbca514c6d98da1d2aa51c5f1233f0fcc58d4c6d8e8e19cc922459d836a17cc2fa85f118e231ac296919f187a1674415810f07c2072a2cec5f50be231c4a648c6d0bf616742cf8c7314fe1c14a51519f8bea17c463885f318d614b42c38577270a1ed40878799105604ac03394c918da532c2cf919f14fd532e2fa85f118e217cc635852d0bf553262c985faa98f087c2fa8c4b043e17c43b78c46a9831b0c3524bc5843e2f12761ce9d297e087ca6081391d86531c5e2c5f70be22f142fa876f1791531e2f985f50be20394635876f18d13b0e16885f50be227b44f58ec30eea278aa60ce9d013e0b8c16882b50be617d4a63844d2982044c38983350d22183c34987df0fb63bbc3e4834923a60a7474583e10cc63b7418c86daa9833a74a6382d1043e3b0c08d8dec9d87113404f82e3056a1c4c19a860f0d261f7c4f087c907c20f8c8e98edd29823b0aa63c2d1043e531c22c8ecea98f2c4ca62c3f3187d530e02a810893cf17cc2f889eb13ce14944f24e9d85a23a72a60ceef1d160c641cc93508e271c4c19a4ec39c060b4476154bf9bf20b4473054bd8cc6477aa5dc031042d52e62f985f7015e017408854b5a96a3b3475382771cd952de2dc874aa96b52d4758827b1cd552d613982811ce90bee7548e9105f63ada1c9c42108562f421c8c3930ae20e42a59c27704fa3d52a58c5b50b72024aa57c06300ba146aa3cc6510c6e513c902c031230143b634982e506721c4e38982a0a1d30c54157505185d20ce4821d20504810da61b4905106e643a21b4c36906ce410a82cc58d0ec61d9433183190742096a823d04720b243cc1b5915c83b7076c0eb8466a0ab00e40999478a08f411c82a837121d9411e1b18365208d52b636384990a3152ae25e863f007e122aa51c5b902c64944a51855ca7bb149c9ee53c18b2a4f0299bc63b266d02b60a480ad004d52a62b1856f0bf61ebc0e454a78e3219b439e54a5855a0acc05482daa9471c8c0bf87490356528601f863f097a1222a4fc2cb00860372924c3c324915276a4e90f521aa09b479d549da93a098413c8f46a93b3db41319112a903004400f80d49e63520413b826b05063cc2a40d48104fa099479f5481a9023cd27f6d0e705923fb2a4dc0a923c7478c06b5499801e035aa4bc385292b052c1ae5493a9260b0416490daa9273f5c15e8fbea923003400e8168a91f002c00b8168a91b008400980dca917191c11952b18b264ac2a44c593273104c605d81308463192c1184a1da91202fc05c8a1ca91326f405e8b76a90f010c1175485883610645f054838d3e0ab2a40c271219951fe3238230a8fb1d9c3b4872924ad51ee34592028b7716ec40e4101820203ec0135479814a035aa3bc0a901ad51d6023804b0ab151ce9fc882ca8e31ed440687b30bde0394248881d0b76143a9bfd37f0f61)) (q (ReplayFast.packedGroup 6 0x1ef490c8349104a1f74014824305b6385434c86dd1c2218dc02682dd0db6193c0518e0e848716741ee87e1000602641af82b5005a085c3dd921906921ef43ee80290be617dc16791ff05ba090c089811b021a38ca121c2b50fc202641af83dd005a085c3de87dd08ba0cfa104c0510485028e25686708053081c15a82d505a6028c1a5845700521b741048339023638c44148e1c84130ad419c85f30bee044c093810d063a0cdc2288ed8805317d42fb8e8d00a2082412083870c1e0a7c1f080291dbd115e2f985f708ae029402e81090222044c18d8317066a114476f44578672046c0938e2c869717cc2fa8e9f0dba3a6c4148e7b238a0c6418d8e951c3e114408d8334814717cc2fb82dd08ae0294088810d00ba04d472582df1c99026600187e107ba16741af85f30bee0d2c16a82d301320b7422b80a5014604446ee805d05be376a22bc2dd0be617d422b91c508d6387c16f8e1c88d70b8c1748e7a88af3a7c1718e3481330ad404c8e9f1bde11ac15a80a31c6a182474685f50bee115c775863704321eec3de83490fba1e0c1f183e11d8a3b7c1cc80298052111222bc28b1dce047c4f340a38be617dc05140998be617dc36e80991d3637ac22b80a31c61115e36e85f30bea182474491c50632115c76d87db07c20d243c140998be617d431b82190f761ef41a487dd0132377423c8dd30c121e0c6ed83e1238a0c646f244798be617dc19b833908a2044c6f2831d021902662f985f70132028e05280a2813318dc10c87bd0fba0cdc31b82190f7a1f7404c44578be617d48e2831b066e026604c83388697000c3f083dd056a0d7c1a582cf1c2a374436e8e110c6e08643dd921908ae01360268dfd061e31ba026c5f30bee194c120804d00a637cc05783150221115e2f985f50bee0b748e28dfd05d237cc05784788697000c3f083dd0b3a0ad41af82db01520d2c3de87dd08ae0b742f38def0ac238d430582e91d1a17cc2fb833f01c6039c5e1828b0dc1182e22c8ed08bcf02a416e8f648ac317cc2fb847980aa0442235c1391cc5115e15a833708a2115c2fb844d0bea11642238ec688af114422682b506be17d42fb834b08b21eec22b8ec724320c4422283131c6a0e1c63344579d8e0c2c740434b840e086c10b8219006a18dc389409988b23b2c08f8e2480070f743f0845700060b3c1af8d09056a17cc2fb809905ba0bac178834b1c660434089833e86970d2c22c8e24869717cc2fb810d026a52e4725409986be0ad468491fe8053113419b400386be0f743f084571a12167415a82d500061eec3e0921906921fe401480990c1617cc2fb83390226046c0938e2d014a0424026805d18a23a1a050c6930541026615a834b006e18e468480a1056a11e423582b508f2182c2f985f10672044c04c852b0a6a1ac46dd40998be617dc04c44798c1617cc2fb8339022611e404cce991bd21a4c3e382a11c5a0264a6144798be617c429985270a6236c2051c133298502861a5849f08f211ac29b84dd0c16158434982a1014602842f385830aee0ce431a860d098118d69dd84e88c1b14cc3458c648ac30cdc22c8e9286970d2c3498e968053000c1af804509ee1914244849f0c1a00a2001c35f042e000c10c40298c16191402284f7091200a434987bb06920a8404c80d702260ce2014c5610051183631b8651289e0862305c5f30bee0b7417282eb05e239ec70f805d014a04422b0ce99024e0ce225ec11301ad0d2e2f985f71d2e0b943e382a113e238a404c80051daa3144742805d062e0442014cddd097a3a6a001c6370c721834305863506be00a40008003005a00d42b082e505421f4c3f38dd51c823b941bc8ebf07c60d2a6eac4f70912375414d8eed294237c26eacdd5097a390a684c207056a1f7c3ed91db0692086c10b8219000200b401a86350c1618dc38982cf0ac20b9415045619d2e38ec75084f70aaa1582389c7131dd1115e3f083dd056a0d7c6ff8457042e1ef43ee845d066e0b7468444579c2e18dc70886391c1600b401a8dd108ae37d2684c5f30bee0cdc684833e9bff0d7c2f985f704321ef43ee845d066e0cfc16e8d0985e2044c0868df29a0b014c1808c5098bf39ec3e38e1c98b317d42fb84468fc331641ee859d056a0d7c2f985f71c023aa462f82d51d221f843dd87c324320d244128d051a123adc3e38e21014a044402e804d1cfa0bdc6284d098be617d42fb86dd0d2a471436d8eb11cfa193c31b86711d5e18242568e211bbe04cc0864d059a0a3adc18c831d1cfa18247104d0585ba1a4c3e382a11c42001418b8c511cf931ce637829098cf014c1044c5998b2317e70082cf1d69316e16e823f041219540298eb7062a388262cc3dd0b3a0ad41af85f30bea17c470082d51d220f843f087bb0f8648641a4882513e23adc36e86951d6218dc62c91c50db639f4327866f05e63ee262cc2dd053e0a743078005013e0904710831b1cf91f8610385830b0a161c2bb821b042e3aac01a8eb909ee0a6c71e47139bda39147788ee308af1554a5543dd8b3a37ec6ff83dd08ae39e436e8e7688af115c16e8e69056a1a4c3f0844d1cd631647378c5b089a1a4c16e85f30bee029418b8e670caa1c4c0898109009a481c12047138e260cd4002904298b31adc16e85f30bee100c4f8832506420d24052805d0fb6042408983348fc3) (q (ReplayFast.packedGroup 6 0x1cc1798e9080e7000c23c82ff00e63ada3f1c7e304be09a46ec47e39bb609d473342e180e23164170460d86560cb4177ca2f0ede28aa170ce211c4e114417085e705ce0bbc6378e1c85c3389c70f82e10bcd0d2e20b842919bd0be62fa85f705f233bc20b8be485f317d42fb840908162fb2038c0710c1a0be41a5844f08c6179a1a5c07100060d2c77047d38a1646321a5c3390b0a161c1bb83a906950be617c82ed05c63a5217ccea905f23a423e1c2810506378a1a5c25d1d523b1c133827f05020d2c74147918be217dc0ff47898ef61dc468647878bea17c4338ccf90ede33f2038c07118b1183623c860c8c9f00ec048460d8672000a2cec65d0c190ce6a5a83390ce216747534339a96a097419c8e6a80e3000c12e80710c9e52d433883399cda099c13f8e6706723762338c25d04be09cc13a8e810672378a327c0711d4e39ac001859d84c209e412e94b51cfa0ce46ef446b80b2095a1a5c25504a6197402c8dea81470164129407188f201c4226835f06960b440518eb91d223adc700837706f60bf47518e3d05e30f8c10540a388f20d7c2358ed11c0a028c7498ed305e2082c1bb83e31d7511ae23c85d101c2173405a82290006097415a826704fe0a04305859d1d1a37f462f846b022e1baa2cec0590b39182e6e88def1bba045c17886eb0f8d167610785d104a6095c311865d004e3bb41bd814c8697000c2c285871de20ddc9a8834b075511e600182cd066a3a2c1a5ceb51d9e097413f82811bda016412b865d1dd10ce602c865d04ad0cd675a82671d9d01c6226807080e70cd416a8c6b18de01ca19ac5f30bea1b748e2807380e60cd473382771d110cd6135825f1ce901ce7358eb104ca39f2038c003066a1b74a5a8003066a0b440388e011d5e0464039407180060cd41688071022e01ca19ac25d1d6a3b3c13f828104ce37b47748e8b00b2195c12b407180e2026e70282671bf901ce00182b50b0a161c05b809b00e201cc01781c101821e3c3f1935107560ddc75c833b05d23a3a039c0a300e638f4061c37b1d71028e71f837b1da501ce14082671d1238e436e837b1de101c62f985f518de471416c40038006167400183f308f1000e1a580a3089a000c05b82b506be087c16d82d30672030c03994bb0f861ef441287dd00e238d47128e210c9e38c4338833505d6182c1458e1c8ce30494716464f8c6e19448fe460b9c4211346e98121067d01c603994bb0f7a1f742268071022e0cfa038c07329761f043c487bb243200c405b85f10bee3adc6828e7d0c16377c08a804f00e20634728813d03f901ce7358e791c360bc403940c387ba02bc2b0828e80e739e4735844d013648f408b87df0fb61f743e487870f2218446828e670c163764015804f00e6030c07585231ce5182e14586e685f706bc3ad42f385e60bec8e28e7c8697000c1a580b705a6087c23c83f30b3b17d42f884f9963e1dbc58d44798bea17c4623876f18950d2e1a582a70146000c15a835f08f216747358ea929760c4418583130f76388473e84f91d6d167616e844d06be16742f985f71cde52ec3de87dd247a0cd471381130242042402a8de48b3b0b74226831106160c4c305859d066e399c3ef91db2975182e73c8e352976482c91e459d866e1f7c8ed87c92976341470d44f9a432341223cc0a300060ad4166846306220c2c1898eb51c663bbc745811700a62f121a5d4090147028c22784790146167400180b7056a0d7c169864f06160c4c188860b0ce21164735834b09f252ea338ce6d1c4a3a04a5d84f91a09193e3e980a288f3316405187d3089f11442278ea68147028c23c864f0b3a000c05b85f30be217dc16d82d31786305c33881ff13e20ce4042801b004200941478111236e0bba60bce510bea17dc22391c71cba0bb470c4bc3800602dc2ce82d305b6028c23c864f0bea17dc49189f10bce111c72e49f18d3208542f885f70ce207fc042828f052e18ec32e8633069e037c15942ef85de27c219cc6dd18e50bbe19c82ef05fd0ce619c8ea893e338d476f82ed1d6d028e23c864f0b3a000c05b82b506be17c42fb82dd05a60a9c051867113e207fa121c215048a091c121949493e308542c38577010a06ac147814b02be0914123835d048718b401340a38be617dc7238e5129761ef43ee83350226048405194c3048520a660d87f98ede305a327c64f0be21fe41f9882913cf1dbc6af48298bea358a3fcc5f50be21e0e5c7876f1715193e3c1864f0fa61f862fb87e10fcf105c208840b17ed1f862fa85f70fc235042048bfe8fc317d42fb8405081e30323e9c45d1d511e0e2ce8003016e16142c383a90756316418582d28e27116c22e8ea68ce317c42fb82008c9f17d42fb84448c1f394422c8e588c1b095c00d86328c17182c75b407f826e01fc15380b48c1310a420e8c008bcf17d42fb8ce717ce108c67e459d843e11e42ce85f50be21dc4638459d8ef611e62fa85f108af315c3b78c5287bb0c34a5c405180a231421a5c5f50bee111c222830b070e316c73e43038836358a17fc2dd06060bfc71094b91cf90ce616e82f105d6389ca5c8e82848717c42fb81130402375a051c5f10bee044c08b82011c3102663318256809b0e3411f402d8bea17dc014c4150826101c606400387ba167415a835f0be617d43f08003013200b410b87bb0f86) (ReplayFast.packedGroup 6 0x3a9c6ef826d1cf905363b78acc818701fc016800304ba030a038c07f005a000c12e8071018752d43e1865d00e6016404dd41904b101ce039809b1cd609e46ef409b84fe09cc6ec40739d4e39b413a8de280e301fc226802d05ba000c12e82b506be08a40a68071059a0b44061809b1d26381404e820b18b601cc02c82590cc60be434982a106921f6c19d8113022e02347128e5903420c5c71f878118a5082e749809d089a0b7436e8ed10d260a841a487db06760494765409b818601c416882cd0006053403f844d005a097415a828104fe099c1c484612812179c04d879108c5026e1c480c300e20b4400182ff0136000c061802d029a01c4140825d059a09fc133846106be01fca04844d05ba082c1f183dd0c1d1e4636e831713ce182e3058dd28bcf316c7088edb1c860c5c18c81c1005e38c417c87e523d21f1a230cddd1cf6158474d43898006030c133827f050201c4166814d00fe0dd41c483c1281200b4001825d0bea17c43c8860f07c6502a1c4c3750006030c133827f050201c4166814d005a09742fa85f7071234fc5fe8d5508461e441f1860e87130dd400180c304ce09fc1408071059a053403f85f50bee0efc2f384030712435c2308de103422baa2f3c003005a09743c8860f07c6179a307cebd1bc23b043078e7e8f233a546ee8e7b1d36183e18b89e68bcf17d42f88d830ede35fa061c0c300e20b4470082cd1d2200b403f844d05ba0d7c71e820b07c631cc7514145976a1dbc5dc40719d6a3bc4016815f0bce183c16c814500e2197433186e280e311b41bd8003029a08ac114820f04ba17c42c385f70aee096431980590dfe06ac91480d103fa01c2307c15f00fe00b418584628bcf000c115814d1de20dec0af85770b86156412e85e700b24d1c12c45e780063b3c13f8dec82bf057c00145d18ee6272214fc29f04ce09a46f1429f9d0209fc6ed415f9d9e099c74540719cb201c413f80591bad0536016941900fd05162e785cd298101fe01680030bea17dc0af807f0c1e0a7c7548445070e053475c85e70ba20ddc1bd830b063205122f3c5f70bea11142f887c306160e647488ea307c644ac6b0414d8bee17d40af829f1d52111403f860f005a000c2f8814d0f860c2c1cc8e9118d63a8a14fc8550006057c2f3807f005a0d7c14f87c306160c5c1cc82d506fa0dfc358829b13e21e44723429f90aa000c0af85e7070e01fc01685d106160c641cc814506f639920a2c02d05ba0ad41af8e371ca63934731814507c61a4c62f829e90ab057c03f8e5c8bcf17d42fb84450bce314a0a6c07f0c1e057c2e8814d1cb9174603f80710005053601685850aee093c126830b062e0c643a38229041e17442e785cd06f6053460b9245004e1a9416880b48f2309cc31c80371d26389475d83e310a91e1e3b78da880ff1e44389807e8bcf09742fa85f7088a179c754407f86be0ad4001802d02be319412e85f50bee31bc03f84450bcf3b1c133827f0bcd01fe001807f0f0e3b1c1398e6f06ee3b8203fc02d0b0a17d42f885870aee0eac108824d17da06ac0ac807e97db00b42c385850756093410885d10bea17c40d0814d00ff2fb403f478780060e643c383dd86ee0f72637c003005a057c2fa85f71d52111463783990f8631ce1bb8eb898df17dc2fa8ea9088a16142f8858707563a8c1858e9118d70f8c6af8c678ede358a632c5f50bee319c7548ea71d6211141378285070e39f46ef831706160c641cc81a11c423a4475b8ea318ca38f2633c5f50bee01cc0d08c53088a0e1c62d831706160c641cc82f918ce0a047608e9b1c8631947184c679c7e38947498ebb18cb05143e383e318bf48ac1a24c5b98b63a041358ecc98b7099c1408e8898a73b1c1408eda98a30efca1f407180e2394260bc5f50be22fb64be8bc58ede25da4f3c6dd089e0c8c32e8258889f016402a832282bf113c0af47f9854e4fca0afc5f10bee2f143fc8bc50be2108c4f3407f805a17442e685f10b0e17dc2bb81ff040201fc0d5815f004e0a9c07680c9016901fe2e885cd00fd2f162fa8bc3971e0fcc6b1407f827201fa515cc1508ea303a4f8c5830b0a161c2bb8e711d5609cc764482581ca38623f0c5f50bee1f84412860906070c0c60d48258fc217d42fb8bf91a9a1f8e2118d388f871e1c7538e6b04c239f23c3c7871cce09cc740478784ce097c73645e79d0637942b0c65d08f3016412c42ff9c7e099c71c42f99dd60a0476842e18cc60952038ce4b04ce3962016c07100060b8417f802d1c3a099c712402d8bee17cc086802d05f20bfc0018071005a0b843f1800300e20b842c285f50b0e17dc23183dd06ee0eac22543dd9da6099c74742ff800601c401682e11cfa0bfc6ef826d1d4d0bfe2fb85f300e2388408682f9826e11a2170c25d0be617dc1708e21021a477c32e8eb11d4e0a146ef81371ca10b8612e82e105f238c432e825700b2389413f8dd285f30a0471242e184ba17cc2fb810d23be197403981371cbe0a0472c407385fe1f0c6f5402d800609741708c5900e60be41ee802d23be114e32e86630dcd0f761ee8e9508ba0b7c3c343dd88a20b9c2f342ff850609fc766402d9cf600b474142f980e60b8400183dd015e158423c87e2805b0f8417f802d05f10bfe2fa85f70bce3004179c42b1ac501ce62c8ea90be617d475a84530f0e))))) (q (q (q (ReplayFast.packedGroup 6 0x37c2721c6cf01ee14723a6c5f309261d32720c6450c7e1b8226bc21b28a2176426b867f268138e671c82969c7f107c14f4e3d8e4e18bc31093d89c7708a416d45058af6141271cd381011d1fe619387f9064938de10f93e49c6b1b745fe4e338c961c2a718c20f06f938b68e481a697ff103c2048d408fcf1f9c5ff8c0c9c53002c00681069c4f16bc9014e25899e03940e3935d0a1d388685583e12109387e33b868124ad3876366843b064d386e87282bd2251386610f828e9c2f11bc29d858e972738442928b929c2b0324067802682b716b40ad92e69c27489c14b4e118a4614bc5d44e0fa282405c28591449c1715ec9d14e09842a08441d54c6f82fe31bc0d64c6b810e31ac5f64bff88122ffa703c63f2451381629b881e9c07230c4628026916322cc45880269c03168423a8813902612ba6ffc1b5104537f621d872b02fe4c0246cc38506fa1bc41ae48d791ae23640134dfb881610145b84df98af218026fac6010af215f428d85db03b92ffe202840b17fd1676108859c9be70f04a53419582ea06526f8c5a5253537be2ca91dc9bdb18ec8d3473d8b4a1cf2304c4110c110d2e215834a9bd709eca594de982ee4fba6f2c5a5267933362fa8ccc8673192419c4de380c241626f0c0a9293d377e2d2943c9bbb07b4a1b4ddb8b624a8a6ecc18726f5375e2cc936c843717d490d4207840e086a6eac59327110e4e2d383929ba707c4a1944a586f612926e8c51f0a3a126ca2e4dbb83ee20f26d8c7290e4a495c92087668e9b14e43a64d558a521244286434782fe022c1a34d0d80b612dc24e4d09899e460a67cc38506fa1bc4384473d8e320f0c39e4ccd8a7611bc2dc871f0b1d31ce20d841f123931be2bd83aa98d7188c30d89e70d1d31962d385e12499317e38f94b698b745ac8aa82672231314e236862d0c3616b42ac924d02c61c2a60bc7530bbd2ff6798949c97db11b423785b7098d2f7e3448294957b529416a4a0382aa416a4ffc5b708da11bc3458abc93e302ec7ce49ef8bea14ec23787e18e561f824f3c46d08de021c2db84c2936b11c42379402930b11b423793d490ab16e429d846f0e461f860bf858e8f8752240e44791843e0a5a389c5b527bd183e2dc92a28c1725c423a89728b0f26344c28475131d03be07784d90a350e4e2f08558867315542454335866a31fc07189fc866b03a407289ee85e302bc34f90e880e717dc19a8113018611a42f881fd000601cc178833916110cd6389800305e20e4c19a846901850e4e001807305e22c2406185f1072627fc0f9860a8727000c17880c30bea161c2bb8393035a07cc3b78a028727000c03982f1161217cc2fa85f700ce022c042860f13f2280c4fe89d10922166c4da81b10bf620ac417810f0fee461c25989f30cd64f941c989ef01d2072a307c5f30be2183c3c88cc30a5632e23c8c52d0a6a32d2307c5f30be227fc4fe852913f10ce62c2939f06710cd62c28577076a4d8419c42f185e20cd4246860f05720b0c734460f9cd60af4748407380e61f0a19cc5f50be23332039c07301860ce4a5a941900590cd673b82c31d690bfe02286452461030e00187131652030c17882ff1cd60af4748848d1d690bfe00187131652030c17882ff057239a42468e7685ff000c38982c31651057e36486c30c65030e3c8885505fe057c06142ff8f220dd417f80030e262ca42c28587066a279c1d487e10c1e3a524f3c5850bea161c2fb8445088e09141d5433580061c4c59485850bea161c2fb833513ce27b61d5844485ff0dec1ba8791044e083c001871316520bfc15886991de10bfe2c285cf0df217d42c385f7004202a47788699055a18cc12483ab088a1f8417f8e0890ab000c3898b291ca2215415c8e4d091a39824f3c0030e262ca42fa85f7066a31641228444866b16142c383a90fc20cd4754479180061c4c59487910466010c023803d0186215672882c71bf11e46323864b1de1183e1608e088727000c2fa85f707262f2c643842318f10e4e00185f50bee183c1c98bde8c1f000c2fa842b083e32c2305c5870aee4e4a2f3c0a92425170e12380648ac3004406e44618086522a19ac2b906690f7605482aa871319040218232866b3b742468e9485ff0b1c75442f98cba0952178c2f11c020b0c6fd42f185920b1c735429f836a4af20afc5f10bee080404281fe80ff190403f40c38be2161c2fb857713d901fe1468071807a08ca016c28b0ac100ae3318258800716142bb80710e96030c107807f0b0a15dc038802d000609742e785cd053e10b40af865d06160c6412c801b00560b4435292450e8d00ae015815f00060974016807f053e10b432e825900b20c5c18c830b018601c422682dd056a0d7c2c2857705f21d1c1bb837b05e209fc30542f19d763a4c1788e3e85f3381413f8dd08057057c001825d005a01fc14f842d0cba096402c831706320c2c0618071056a16142bb8ddf1d223adc710809f0f8e1f543c78eb505a2380408a802b0182070471e820b86f61d1a0afc15f1cfa3a9c001820b005a01fc14f842d018601c42c285770e8e1c141bb837b29563a8c1c582f90186000c168833485f33abc7568e3d0b9a170c70084fd0382138c5b4415f8006082c016807f053e10b4061822900e209742c2815f059a1b744f3844f08d204dc90e8090853f118c03f420b853e) (ReplayFast.packedGroup 6 0x457aa6ac36106ce43daa69c3b304760d0c88654d1878e5102232c42f08c94fc6218872b0b564fc2183c23b060d533e28c851d0936041a017c02f03820302a66c2772409014e02982e90481532e86e90f504d6433aa63d06b20de0a0483954c385860b247f44fbfa1ca0b1c7df54c1a98209dc13990aea983425c13d9090a7871f149e14aa7889a2a9c1d854bf8d420ab2a5dc15f0dc152e60bd81e923594ea62f593a8a96b110ca4454b38a664e646f454a78e320f048d254a38e561daa6fac0f51bea07bc2e385cb0a36527e2c581dca93b13443659453295a1b9c37294978c761a3aa4ac5bd039d522e4159432a91305ec0f581e2a8f71adc75754718e3e4e7aa2ec77116511a8e35182aea8a3054c428531ba6360e02a27c17f0e463822a1fc76f1a993b2692b8ec88d071a0c33c9256a87b1dec3b78da6a86f1dbc3bd8d8ea86707342b3c5670bf54a6e403810f25354c4e3da9399101a158c289528b81ca043c403931308061da435b928aa71f1dec9c74ca58032007c0834bff8e0216ac65247e797fe1f9a6fac1ef1be937ce2d08df29bdb16d46f65297886a4a5a73ec593250135462ca8d5093ef1a8c73e40df87320c2c06f89f70565065e2d18196995716d465542438296090aa09c52b28e14ca62919328a6cb14ac9b253458b2a4d1296fc59925bd4f2e2ca93caa7b31cac9ec53038b324c0a8eac52323a9502e38f8a7aa8131b0c922468d89a61a92263c68d098d4fce1bb93ef8de21c429f3c06918814bc62bc92f09a0f03940718d0693d714b49ea89eaa7cb19f43a453d58a5a4c4a9e9c15525614ed635686e89e9b14b4072859b108212444159399100e3d329d8c6cd27294e8e047829498bb1c843a549e993d201ac62e539b8d120a5a7c8cf910242406a9c7c76f1b59211e1df8846a70f01a49c352518b5649429c4c06f23d54e1e1df8198a707006c010846f020e146a9c0c67d0e894c4e403810f01ca07340e5856f26253b460b981cc876f3b4455583b7156d4dee09c84c4a6f3162c1d6536d8cbe1cba40ac04310294d8620f8d38a6830cb40974ee7843e022c773533d8a764f4a98fc6b10a014c6ea09837c9b0f14b46c34e31842a38c2980c28d0dd14bee34584c0a5f3134428e52e789a25052950c24905214a6e072928ba70615bc2895227836a489a259c06d0965495626893aca487019c962523d8e5610c43b45231899e48ae0729386a44f038c9f3421b89a2086a90dc4990a3d484e8e492aaa4171094901c1b125d906be0d781cea3fb495492051f387c6422a8c2c0110046059a6d8d18501b913862708e048abf493c2af85a923cd33766d88764985f191491443cd985e29cc1e68aaa985f0f3c1eb8c2e82db052c023816c8673012419c43d5877a0f54523440f881e33728f4c5790a35477614a92f9051d476e2948ba5175a134472147cd8fea1f328e9c17f08890f261e483d307aa29b25ffc41717fd014613480508dab1b543b551d181ee1b3c28f51c98ffe20c28e1c6b105b546de24885230961469e02e8258a34b05dc212928aa31b1914321924ca30f05dc212925b04764a828c1c04102d111063b287630d9a1102758c68b1d6133f620f8cfca2d7133c9bc495592aa14a44ad5145810a050a898c1732322071a709c0890d16384c81a5119817611d442650ed83622132874d39b09f9435e8e8812e80eb01d470a813ea157186c0134cdd8826337210ec6390439136e8c284daa0b32e542918ba6a0a301740834eaf88ea3abc7c15043a8b2035a7dccec30d96171c2e485191f3b16243b14f838a464bea764d2471d913cc6122872b08760eb2778c0d1028537e62f18df926313bbe2418c649ddb05cca204ee996160ccc4db4aa7877a0f241ea8aa68fc710a43f14eaf9d5e3ba2775c4751dd13b762678edc9dd3165c2a14ee78d160a5a772c08b28f5205616588149dc719142424ee181d24ee276fc52723493b76293850e8adb2024407856d103d3b6e2c087629db3169c8f94ed58b5e124c2614ed384560b52768c3cf07863442767c795025d3b3624793b09d97169ca2c8e7e992b124c2d78c951c4d3b26395843b0ed53b1e395843b15293b160a7931e9d871b2c8e185fe9c3b091470e4ebf8bde3afa760c72b0ec53afe26780e50a4e38940e385691d7b207c3d84ebb8d9a0c8a75cc4cf1c093ade1228e189d6b0e143218cf89d6302242644eaf901a205a756c6cb0a393aae03781989d53010c7264ea78c2a4ed21b9c37321ed3a8e12d84990cc6148260bc62d0c5211c460b4ea1851e3e0c14b4e9f814a3a5a74dc17f07593a6618582909d2f01540834a7b886a2a524d5c0870285193653d806d1355012e025864c9d2b1a641594e93865a3c22748c04704693a3e15c91309d1b0c448e34e8ba92e0dfa744c0a5020d3a1e0a5835a9d0b38e403e82969d0718543974e8184a6095403087c49cff169c8f9931b072539f605982b29cf71a641584e79841e084c1694e77843e0b4a73ac21f05b539ce2cb92809ce3191c11a4e6f80aa0232736c431261139ae30b86270e1139a61d283ad03060d6a733c17327b539961ce839b0b1d398e39587689cc30fc45644dff8bde37fa72fc6b901ce144272cc6990559394e044938e902b02a406c45c1902a1702726c64b0469392e321870889af1b2c26b4e478f661e846f84e45a486)) (q (ReplayFast.packedGroup 6 0x328c48889130d9a5574a32d53d28c9557638f9357296d1b5e38f86d699473b1c651877b28cb287c5944ca39522327caaf8bdb2aba328ca32555f8d9a10fc56e953d08c62ca2a32ccad1522327c4898911036a106caae8ccb2a7a169459484352a3a0ed4a328850aabb32b4a0583e91651475623a91d4aa3317d417095191d01556e18c82e0aab307d498b41cda826073249ac1551269555e99092752aab17841da545183621664a285191a3224dda9c3c59f03294dce0ba93869f3b10dc94b80970bba4dca756c0e101d2330c3658ead0a3e17647ce55539612495c347876309ae1c5466291a501d255463f687b729ad245648887771229245e4898777122d07860f181e10b1a1774a18533d804200940dd933caa9f18f4384954d8c421a3aaa5cca10eee327aaa4ccbb1982086c662554780d255160da91309bb307b46ec55438b3e01a4196852d01ce04bc3cc88310bf554e63bc9539195d55063b88779199d15ce2f5852b00d615caa9fc6b92a2d54f63bd8779199554ee76186cb256f17249ca4cb3996614a495b4cb399721494659553987ce2cd2152d4cf021903ae28d86da813f027c17e850b01d60a92a9bc08f2193005406a4fa589c6048c5184fa19f4202f405f89989f43269c05c8a4e85770aec05c80bd174528de85a873921910aee51b80bf13950ade15d8fa5056e3e8215dc2c5057641a2a9ac2b91f4954ce15a86470d6954c631386b4aa5f0ad406d552d893e023aa95c0ff109d54a60b18ed8aa4f16bca0d93aca7bf16d439193de84c741e483582631e3d545ea8b8d50aa4b37642ee87beaa4701ac295812aaa434c8c2c7551f8e560eb2a8ec43508cd546e248852b0a2554662ea93948a8b054c2a255179022201c7c151bb83f246ea97ac5e10b4e1c1463294f925e954562ee81e0a7bb02ec475879527b9544e3829250aa2300e4047950f802a035aa86c5e309f9070e0a981c2aa1716c40f8926caa1302ec76f550782ba493aa82c1f51cb9540e24f84750a623ebc9d390baa6571684995550181c653fa2adc7050ab553fe21581caa9fb17142c747a791d61e9a299d2270a664e6236bc4350b721b5aa7dc475229d53e631f8742a9ef162426154f588424b8635c875aa26b06c4970502d8b6a1322815d0f1221e097c89e40ad82f602b2748c64b1d210e9610a82110749001632a869305ee0012789d02d1e2612ac8154f51a26a12ac7a854f38bca11ec27d54f1a6ae1b7aa77c52f299116ee3b789cc8a2b1ed440687b30bde124407485bb0a294fbe39185b925661d1c31e93eea35b022c8d64307865a0c1a129c05d061a094aa76cccd12f953ae38c81772487106c2d080e5036a504c0e74be39f4e045478f440f881e490c5fb840717c5490e202840d17c91b5692b86d48fc317d43f04cdf82fa46ca207c409081d136e26d85de857f41ac84082bf1f4d320e1088213064531fe6738be70836337a590c14f24852a066418c7f16422a0263dc6cb27292c8663d81f716520fe459054e98e464e7a63fcc83164231fc643c3f916513206391883698ff063463d844d18fb4bf41da4c7ba85a53a441e8c8118fa4c8463d876d190e3bac408880724f61724936857b0ec61adc3658f8318fd53a698b8c84a0b701a42cc9191053d0dce1b9905aa68b14c423a9344a9cf124429580e5283d5396a5b863d0c1d538e0f58e5c90430bac35e47378b4214ac3fb87a125561cdc6374573892216942b988210e721e146374a1f886a118a4e3ca1f07e6271aa10c49128411b5e3b492a30eca1d2c36b863d24ad538673685c912994e2e9c585fa8ad31ec43da881f101a15a428a54958bde202c407881d0f725252056c1eb0b6602b4a4454c187d2287aa5cc5c90bfd4d5e78b874f272902b605681dea53b0c74373527d8d5a18ca938c63b0e892b7638f876894670b7416f82e505c641ec85994bd200927a6186865d23bd193632689e900de01a4519464d8c9a2b72918c63f091539762d9926c9cb7397472d858ea10f0f7c1f19086a44b197477850318d6213fa778c3db04b201842c74e539b1614ac6ce4e15802a00340484793859a01fa120c1191f4d03ae07587930fa9001612080050541344e2ee81e498df168c9384c6b8a664baa4f3d1a9029e39f24d5c6cf0dc9264681b9225213d25360fb927e926b4d5c6a848eb900e043c0d8923091cf005c00e810a907f05240dd41a583e6119a0adc83f03e6021c778815b1ca6069241fc83f03e631ac473817902fa38544d548e783e649f241fc15b03e6021c778861d002248a404385b7235a162c261415b83e6021c0ad8215042226ac94e80b701c2239c0d294b918de058c3bb862f0c56083c312861d042a253449c88eb119605dc41f814f2061239e0f9929d01c2021c0ad883d1322084410a81a5297231bc0b188e7129224d4689896282b7279c0ad48b3916e22cc20d88a082b707cc043815b298238540be927ca9bf35dc1f68d34a98f02bc15954c183e626aa8f8c2970522016412d429da982531a11fc29d23e208fa91bc1e902f61c7c91b40ad835a06a402a803b015942ae10790ab0469537601e94db8c8208d2716ce0b075105862d681611c5953663788356a9af06d40bb841b039d3a461bd8e90a9870154047800d02153efea618fbea9ab07bc990455b8b5a156a026c267009943bea6a90ef06da) (ReplayFast.packedGroup 6 0x133c29388eb017620042744a87a00a54740864a859912073a4f9c1cf19121d5411889f31402073c6e98bdd0e761134aab8a93197605cc637879d021e201c9b28cc515071b2c66349f3839e374c3aa823117ba1cec0fc942d264249b441e8cc119762cd42d98cc9152605cc96f473b839e11345ed873b1962073c6e9875504622f7465781b50bde48f465085f9107a50b4661951d199233046628a810a6e133c0748cbe8e77073c22685f90e762a0421a8cb108cd1cee5ed81cf19121cec39a923d039e374c22687550462555c54185ef198e27cc65c8177078603a45448a8729ae12443d99413103a267429b81f9107a2a3a4f9c1cf089a555c39d8739150a325c64d89f303f250b441e8c9910263272663c1cf1d865554661cec30b9249b42bd87629973326c1e18a8c994f133c2f580e902ee32e465b8ca70a6e06d465fcebd29ad32e624894951f0532c60fb8c7c9947178c4a64bdb839e2f6c644c1f71cb92f6e651844d17b615046444bdb839e2f6c97e8a8e97b7073c3aa823117b632b697e8cc897b7073c22695571ba61b2c3aa82310e721cec1e189f31cda17245ed49f39506325c64d89f302e601ac295936e9947073c643c1f908d12f6e0e792fd076a49ea59bc5a300d64dba541cbdd1506296a454d113204a0bd489748a78422083c1484231990e2cdc0e78ddb0b621c7c3a5863d0be222a445391990d0e54ec3448f1725862cb45958b2f161208c429e852317b52cde6438b36993f07640864c8b898240b432493d6990f23f46434c858b121c749a74c778b621a1c3a291f50c9232525edc9e70e3e495c48b8de317a3487c9e148138b2a11d42918491102523f60e7844d25fa23f45e6c1f7262d23f60e783b5262d073e0e788fc979705fc8fc83aa966711a45944aef82fe06b4235842d08cd2a46072940127aa522a4f3c7210ce61d2a48bc9152282444412f90f2922b2454870826721a5245613082732205244603f8006921b1c8438e890b8dd24f8437341cf839e1dbc65883f3166d211e0ba884692133d547a0825f1e6d2406219846691fb2bbc59948fb885e118a46ac35b0751234e0f684668a6700ec9b14397814a45fa11cc1b12732496a0edc1f32725073e0ed8533039e2f6ca9e88d2839f328c2998a8103b654f45948901281a3ab40b98cad083e06d40e787b3104e1e843f59423195a107ca0681731996327c38c83c3294e0e5c58482391bca019c14a866b0e7914ce0ed8777195e076ca9e87771946240448b8915281a234c5ee8c85108a14cc65d85290a5e3314a4e8cc08a6724040ed953d122e24543bb85331402328c642940d11a62f7442288d516122ca426b8cc50a4a330447e88ff2a9623ec1df86e70cea554a47fc4311cc61b149ec48fd8cfe4ed247dcb09190a107ca06954b05c20efc11d925920f6053c48683b491ab235465d868b011240d4a2586e90d7e191435a847b09ee0ed40a148d58a5214bc6629453198114ce48081db281a1ddc651953d11a62f74642859f01c632bc9f48845021e20ac29948d3a8522ca2444c43125c9076e488877b16521c7c4808c8b12221dec594871f1202328c54887411112279c47f81db11aa00641088011042623ec469921d0d1210dc48480931e7a2c2246ac63d0e824fd421b8bcb17a22f3c34492c31e2e2c245e686f118ed076e38f85f50036008400988fd11aa385c155921d0d1210dc0ed890b01262c240378f0693cf18f43a08b290e3e10c41d2876527ea119c2e48025002611b41da89058ab2240e382816691ff328c4808a91038a1d0438f85f513ce1c1437d83570d122c246598f1711f624144818c7711fd32ce00d80250316385a4f3c90112221dec445cc891651222631e87410ef62ca438f888b11123c5c9fa9357243a1a2496186fb0de238f420184370d6e0b843658b090462279c52d4c8d8a525082548c9110ef62ca4480871f0fde3222488cc8d0e8a1a24488491388620eb2488cb09191a4a8c2da87450e3e1fbc4808a9119462a04489891126ae1b2c33e86730dba330c659832b16524f6464f82e1077e08ec88a4cb3952232e4584806f198e3d8403f94ab207e32fc65994faa07f2c246638a9126b6024c02c948f1666054c81f904f04c2412a8aec5ab0e95144e035849101ce14ac09792a90a251a0e38f85b50d061d2a886c5ab208f3c5c3a54c8d991a19cc648c6c50dcd32364898911191a32b41f68c90991f444c13b90fe991b1c0c37e925724824e52645c74b0b5632261da846898f316549404c77870e08ec1d983432a324432480c901195a24041f98b3298eb07cc23445338a6614b44209548921f071c4158566921b14a42928cbb0f9e3302480c77719462404657877707e62cd2480c90118ea24141f988a692031dec594871f246e4a9c2dc89ef199a23544838c7302e248740da890b12021c1448787c30a5226d44864901920e0fb44804c758e3e4a9c3bd8b2929ca48dc2dc8c5f27ea10c4201947110b6557490e8f171612546411886b70d961bec37889e7179e2f445eb8bcd17a614a48ae49e798ea322463b8c9b192e327407484910a52144c82389e7101131d663a8c791952322c653823b076614a48884c7598ea0fb46478529191931d60da817722ba31d46479421191945761a183b322b94fd638f8add27ea1d92651cca30ef62ca4a0594649947))) (q (q (ReplayFast.packedGroup 6 0x6c0d68901179605fc391922124ce0ea4048835b06f206aa5e5c623003623bc12c8bca9203008400d81e902f6240408581e2979721d442e894b1182004c01280210036042446b8bcb084631cca05894e979703942969021201a4f5413682671d9d06b6650885d1182004c01280210036100c5e5894b10ea14b40d6858d02f6487446b8a91128506b66508bcb10ea21744a584031182004c00d81ad130a02420d6c52d0b72004c0128021003606b40f488d71522250c3438bec979716e40098623003605fc391922124ce10b40488257179606aa039c62d004a188c00d817f10aa1c8c6f3842d04ae0eac1ad837500e532de9cc93c4996b1dbc4684cb187e62342650c3e918ea32a2577c5b90e46379c5778bcb24cd076e2dc939f0b1a076a64ec1b50366228242ec3e910ba32a264bc1eb192d217664483e9193a32a4481885d2a16239242ec8c1193a0fa46548ca110ba13740098903004a05a4010931703e207e445080d710d6054c29380bb1f3d217626789030b6217ac44d8883110a06cc6e981f117ba227c4488e050e362174a7a8901111932a61f988ba993b0fa44608ca1195232741f98882993b32bc48184cf036a2614653887d138e148c64e4caf83f24c5a656c5b10be21c7c7368cb2995317ac0da84cf112a32a43d89377257a38fc4be840312461c7c54a4ca99c0a240c4b94ca782e63afa650d26307e622fa64ec53708ea37fc40084e499371dc44684c978bc649fa4a3c17b199925164a38875109a2512645c013004a008400d88b11c0621a445f88bd02ea0eec2cc8c6f00d611d43d187ff8ffe46da482c46d002600942d585e5120a493263ed26310fd17ee29285fa920711b400980250726240c6324c2b8b561c142ae4a018e0a16b450043438686457a4aec28d29b923064ae83f3118111960f6846497bb1c8c2fb81871c2d2f6e0d8946f27891ff62cd87fc97af2f5c9c78dce97b3405439c901097af1de43bb8daa97ab51d4a6d4b3782e62cda5e9c77713291536357854c96571fd43eb4b298c964fca31ac5eb099e18d2506c433086e2cac0f88a0d19de49b42d88b28979f38d416a4b35a2fe0b4a599c1171de92cbe052946328a92cb678e83e31e412c963768e830e11283659594e314192a9640284e6941b2cac0f88a93086610dc5528a0d0eda4c5c5054aa5965607c441e942d264210cc21b8b2d154a2c945a58cff1a06342c426c1b30b4611d405d815310992c961f98b24954b2a943b68aa2965b542c5954a6b965a29ac0358c2a965b01a40368a9e965710cc5968433086e2cbc219843707e62caa597c76f19dd2cb667583f316912cae3b78b4c96531db46764b258eda2d32549c1ed08d12a3e35886e4951b00f40494a8b851e509c14b4a898d121ba211fc653047d2a1e08292e6950b09848a14a838e461cea11bc00d046d2a06218872b0d061d9252dc04b052528060b1855c93fb058ca89473b8b624e7219ac7051db108c629393dc839f08c43988335039e27f439d818d2a8231f239dc9fd04621cc419a81cf2a821cec0fb8b2893fb08c439883352a822cca4fac06b0b4205cc9b7873919311fee2678153264d1cee118833513e9116e0a985a108b64aac39c81911f02151a22dd2ad0ff508c619a81cf08b608c439d81f12a822ca24fdc5a3261e15124fccf0126723fda39dc45b039e538c22d8231066a5504594845b04622a4c0e7883d19920cd466785f92aae50b44808cbb19822a0439d8a011bea2cd466281532a7d1cee0e7845b046220f46648caf166a116c11881b30e7527ce0f793168463073c11887712a162ca249ac71b084e4ca247ec1870e464d5222dc8fd08b516f6a09881d0b7a4f6a3d3c3c712690e9e0d887a7074d27462d892750d0e48742f087450b12322a47ec8fd28ba08c24cec7232739116e0e78bdd08b632b2445c5a324c9116e19a9541166a2ca422d8a01039e06c439d8c8915251cee2a081cf031a16640a99557076a32eca1691191981116e2a08335199e073ca828b351526222c20b845b28a11cce21e8e62866b0cd45948755046254e219ac1cf066a1ccc3658a8303ee330a19ac335089a073c39d81f903ee555c4fc473b8e76073c6e9883d264232dc5e9926d16564a142d98a888e6727f419a89f3039e374c39989d103f250b4925926d107a2f542e4857b17b251ec3b14733839e32244fe81cf089a31f42f7849113e6168419a81cf107a50b452d899d138e27ec0b9853710263bac399930c94b7073ca16883d13e6168424f873b0bf2492c93684672a3a17242bd840308622a043b180e90d6e2a1452d8b25165a1c646534a8595163abc5474a5b836212440b99451283e148c65e49fd866a073c64389fc866b27cc39d81cf1ba617e40898a8515062f6c2d08a5b0d9a2a040868bcf066a2a1c546806b226206c45974a8782262a145418a5b0d9a073c6e9873b17b617e4540810d150e2f3e5eb852b01ce408a52dca8515062f6c4f981cf1ba6113491e8c9717ae2f3c52d85eb09221c640ba8c7d0b42073c41e942d17b22f5429b881b903620447754c97a47a2a145418bdb0e76325c543c0e5150a2a0c089873b039e374c2268a8699330394295849102e64dd46374c97951a326c6548173270a463c6374a83889a2a0a5edc1cf1ba61134542955717a6044c39d8cb501ca2a1e63e8a8689d3) (ReplayFast.packedGroup 6 0x26144ab859b12b217ec415810f00e6224c89a88b680e7076c0f981a500e6100c49f9203116d07862cd8f83100e235a0b3c88f10b20674460889102ce1dbc46e852d12b225b438f928b105631ac420889312ae1a1ca5b416790b2059c0ce889682cf2304448852d033a22dc0f081e91126167c975882d2352151c4b08167113107860ce81e111331dbc4b64891833a21e2447c859111e0674460898512ae22dc43c8891112f1dec4a948918a5a11b44488893112e053c958896114020ff44974897908220bc3fb882b021e166c2968897255619ac9598c5f296e24fc4b68e0b278e07a446e48978b72019c03681ab11e616349cf48918a5a0634482896102a64ac2447c19d08da240448383ff116d221607494fe90ff1dec3b7897c90e30544455893a90d705cc0d8940e90b306744b4445b836214b407293132536243a0cec19d08b60fcc466484d83f220f22e0c1f9285914ee23684710bca13f222dc45b0eee21620f0c021003610dc7ce810b03c1116e4898c8912260674460862d0c3614ec22d81f9264250b4925883d0b9649b4384857d109a17044718dd30e2f1db44c645c183f2170447289811ba6377491181df131e249438b84032651170626785eb0a6e209c45e92c103661702413c46d104d21362368899112e226c413c52308ea45f222dc53b122623042f588f90f86116c44188851132225c43381b303e2133c41e889b0a6e11d4438445b91f2004c3e1802101ae14ec48988c108b61cf40f888a110d62384426898311c91cf6009801b011e11b40128021107a05a439e88bd1c0621a423a806b1e4d1cf639e89c723da260239ec46d02a640e47cb8475017621f222dc8bf11c625fc43f81f100d614ac41e845b131114ee489819d1182253c231840303f223e40e287c31306377c009802502d200840dd81b50be218b429d846f00361cf4a118c170bfa399498d888f257a1ec48d48827117a22fc7758e02904f151c1f589328e7b18b430d8709002600940b4801b011e11b41ae889126361ecc413888f0e7a45a443e89810f5a22f2447c88307d6223a39ec013004a008400d873d116225144a14983804200940dd85f108e214ec237801b0b4e178460b84630862062c3ae494f88d2244a4a0c17320b522469c28891110221d2493c76d17a523e6236801308de006c2d7885d11f124760c38f30922732a40ce83e70ef22332480c0d1206123f629d846f0b5a1f8247cc08d098523de3b6897c91eb1ac4a7948ef8b4a0f5caa348ed83de20f2446c7b31caa2072443c393094a3192438d3bb2a112176236846f0b5e4bea3e1c46d002611c401085e323324ba42d390e909f61ac406a44c7887a1efc0c38d12833b230400986290042006c1f4819d0f86044c438871f10ba14b44438895111a23b449182b30216211446f84c711de4f7c21e808f1e0d23be311801b04b623ba263c06b098e16d44b748ef8d12044c009801b243a4e8a476c3e9033a1f0c438885d110e223444a88c10a5a4bac415810f11da25049c292cd11bd131e236846f00ce01ac263896e91db3cc447e817111be06d49ed488d912a230429692eb106a1e6c47a806923d625044468ec7124522360739340910f23043e18871022606740098021003623e404788ed112e23bc443806d2816042c44680e71d2523be3e18113033a004c00d88f9011e21c431188ef281621c2476c871281606743e1887110ba23e448088ed0226004c00d808f0c4623bea11825b17bd23b638f81130026006c04788c1004223dca05810b0c46006c12b852d0c5a0094489835d11da039c7868f051e160e2caa188ee91db23b49e8891c92031f0c089819d0026006c47c808f10e2230442e852d0e3e15f4480874b124e253c36e8f7f11ef01ac03488f6929f21c438f857d2739249e460852d0d12225c08980130036023c3118887281601b412b8007122d2406012801b247a1da421b818a91f35014438485d90ba2162459d08721411d5ea738757282522060da8e668f8722043e18cb0915711b40a781531856263a3e1c8f9033a21744608013004a008400d890102ce0fcc44188c9124e231445588b102ea234c64e88a111661f0a455c8f907e6067442e888311822404464892708ca2284422940b1155059e0098025129e20e40b348d3886e234a4a7c71f0bea11b42d585590b921d94a1884311965249e2948985117924061f9886891f30fa465448d7905617ea440c85d0ede21661f988c88ae31dbc493435b90b215c43ad419d86b60de40ce887190ba0fcc0d6ccb51191067642e8ca1193a006c010810906b606b42dc88c118be1c7c6668171143e51c4343846308d2100c0ce887107e62282438c013003602449c2890110e2220447c8983124e03940368e9290e3235c43e88710b3614a411c48d788da14b40728f4d0f8652a49dc88d7130124064648869280222f246bc5c90ab12096343809086b70fa4460885d035a328443d835b11be05ec5e294ec86b725dc296841b152226144b741ad994216e442e83e91182008400d81ad10f6250442a8bdd11be04241008824835b328442e81ad06b653a44a58875118214b42018013004a008400d89ff12862a4446b837983d211a21adc1ad194221744608013004a008400d94e9129621d4296947113fe24044a7894311ae108c54841ad994216e4009862d004a)) (q (ReplayFast.packedGroup 6 0x2c341228b39083e4bf438687391c3e45ea1a1cc7d02aa2d4c65d8b5d0b920d0a1abc15518fa2d4c65d8b5d16be17245a783c30687374c57992751f72492c5aa8b59193226e20aaccbb0e9e32fc0aa8dd3176a2df41e7870b11020d5c1a18b6c9103374c44082dd11cd1c2e3a7870b0c8618f4374415599761d3c0aa8cc11d4e1c2c31e88c9118e1d3c4854cc1997e055465d8b7d176a2c0ca128b6d08620f3c7638b49083e459a440cec71691055697e815516fe2dec57b83cf1dd9055697e870d031a05ac65f81551102280c5804881879e17240b9924b2882271c93a8fb9172a32645d34155a5fa32fc2e48bb1160a05546eb88111032043c3c288812496272a440c173110238fc4458bab16962e6436c9526997f31f41f68b72997b05545c448e7a47a1b2c218872b0bba37640c392cb03ca239c8c94cbb996232e63bb8b5e99631ddc656c3ed16fd32a62a686e894070f3c5014c2b9856499a650d18d0dc218fe31f863d24990dc61b890ea993b4cd40f24c8f801e0242645c407081a343a63fc5b1297131f61fa8a8498e71de45af4c618e9e3c5a615c63d0e95305e91d808097ff0fa45bf4beda5fa05aa5f0c777175d2f760bd81eb03bd2f5e2dc8f17258d2f4e1698bcb9f6e073a5c9c6470c860dca548c22305a60b5435980d6950b0fe41f48b50946313449ac92da940b16e493349ff8c3e477a3fac233001a39ea173c2cd039d0136173804c876b15341da47d78cc60c6412d46bb850e11aa328c693014219443eb87f50d7527c62ea8eda93cb08ac0e749b58452073a4c7c281066d26361c58c3281430b94050498387fe073a4c0c21f039d014e329805292ff00fc6174933893e0252028c2eb00a11e1e499878692b3179428046bd8caa34143e686bc92af12a427189e50d1628c24a7cfe9058244a24a2c2b5094a524a4a1d1e71d224932490c9211b3124fe1e88c309277006c010810692671cc43b68bd69247165493c478792461e1c6d647af8f5e489a495c531276d1d862c487610a3124a62e38518924b12a47d249238ee22f5a490c7791b89246e0578106923314c47bd49138eda369a487c7711475241e3b68d9886e70dcc1b7836d209123e624f93cc91cb1c9c8c442bf829605a215bc2b7057d15c624293b329f10bee45e892b0ae2239417d892303f223e217dc0731f720bea47cc1f1079923960398fb912564c5c3b6892891c70684a87934a91c3103c63f48d782fe547a2a2c5990a89233638f94e4858b0b14a6648c182663a7a2a3c5990a8d1a8e1898f64879b11c41e6446185a21182059c0b30d4522fe2f28bfe917b26d403947f999061fe2458c00b1d0922ae2938e24913717e45c9489981a2470a1e6d38300e50f261e483cc912f178476547e3882e1f8a449c897086a10c44498cd0912f1c7ca728c5f152a246c48c93f4912748dc62f843519a62f8423481f703e64e1466c8a05021e20ac420868719ad22469a8825b00c2487a447c6150c421c8433d915d0e2121f63ca8799021e20c4a19424f849e0eb243ccfbf10eb0b6c0e7485d863652f2131c26310ea2174833487584d2099c484485d84e641ea138c27110ba4654140827f1e8d21761388f4121fe0a0c889427190ba09c4134826b1ed909c642e8f5504e2450a42ec26704de09b47ae485990ba2164a65826704de438a42ec85d191e09cc13d910490bb433c866828121a9216612f826515092136109800d004202bc0c2482796ba1dbc5b0481b862a31823e1c08523f5161e10f938c89cf165c29b85eb0922206a0cec5b303f501ce039819d10ba01cc0ce84e70eee2592273c0730e620674460862d0c36139c4ab858703f22134a16896112b21c2441345878b0e06744608879116e1f0c27489588b0f0674039858710b2259443a876d12d921d66e9885c90e3004c00d808f0042035c44a8971117621ec8f6896e90bb1de44a94559a49a0dec2ac48598eee01ca3e1c5e324961f0a2c3c19d11b9139e2d7846d002611bc00d932110ba130c0fc81f7011901ce0ce80730b0e23720decf831012200c26785eb08ea545c70281bd09cd161e2c38859112216c40ce88c112a621c44b685ff116e21d444981b10bc625646538c8710f121d645b81b10be217ac42a894d1b7624fc2f1896112b2133c70287b1278d21c64488859033a161c4a98073179a22dc4498cad120617244b091bb0f5a21e2433c5990f6246a42a3473d8362072a2c3c19d07f222da17dc7711255059e214871b05f64f1a039c073111e225c0b38859033a004c01285b117ba1cf40f5890302d2219c3b888930b622f740ce88c10026008400d9263130a035c6458587259a258444c810b1242054c0738f868b0f11b44c6858710e227c2433c90310ea5304433886918fa0eec0ba898525be21f239ec89702ce21643b885b1033a004c01086010bc6035c4b68959128e261439e8892913322dc05d8958912f059c42c889108da004c010801b24c6261406b889710f625c44b788bb017622640f588951206023c035860b1dfd226643d8971017611b441e860b1f59225e0ce88b703e24824009802124c6035c4c2819d08da256443c8957277a2582448c073111f06744b2416780e621640ce89f312c901ce0b380730ede06744b6877b11a6254a039c19d11ba23040ce8859111e059c039889683b70a0413d8f3480e7) (q (ReplayFast.packedGroup 6 0x3b3c0b9818d01ca1c546d78b9f265a1ecc3d083fd07fe34ccaab8cab1b7e16946f88c630d16087c37487911d8a3ad238ac0e502e617bc2d1806b0a5612449a187151b7e1cdc2de471582e6168c295806b26de19ac07285b10e962e7c38a9413265927d629589f49d9f1dc46e08ecf173d3b6e1fc8b9e9d9f0ff46998989130e1de46df89438b624b0a2afc31723bd0e8e2ac855e87430e841d18bd08ab3479c2ac455fa8ea250c726855e9d973b2c45a83f912a13b2e1f483f311713afe5428ebe9d871b1c90d4cbd8086536a385c70b197a292a75fcd1507e62d4a75cc771176d0f161e2893e88af115c3b8877b18e1368e56d876f15ad0f1ea1e8da286d7415c878836b22b50bd61e3901705ea43fa1e3c2df05c6402a1e2c3c9078e0f1453e4ead81ea147428f85db293d3a9e1e483b0927f0f24558893f1a551cbe39782c31fd91cbe87382c71f810cf6376872e85d31864aa6405384d60ba419e80529d3f002c00a80dc9d270af47a44e879f363be40c78fde9bbb11c46ee4e859fc60b048914e8382be0c82734ce69057a0b0c8404e69a0d60ae48344e6788de11c428c80729ccb073c70dce1b21ca0ae486d4e1b8586386a4a7c94f039d395623784711c2e01ca71ec6c90cea1b9a71ac0a90561385e70b85189c4b15e494c4e1785e21b3c059851a9c17057c3724e038426057c7b24dff9bfe447c16190d89bff0af415c90dc9bcf1b9432b86e89bc7432c15c90cc9bbf0b0c15e90fa813f1a4c04f4ddd88de146c039415f8d9e01cc0af4dd98022008c0b48e308ac3007c2b04dd78bd63ae26eac52f196d212e4258dcf858e0ae47ed4dc5827a36ee40d86e4929f253c15c82c71fad2a5e00e800f01b9224e4498a969a1703fc0c24d0581ea147211bc2ad0556185c11b4d038e464a541d643718cb21a3a1b2c01d001e03521b1c36306e2414a1b1c36306ca41123b9c77316f933fe23a852f1ba93366022923099af049c08d8f9099a318549a348d78862235a667c3d728a133360b9859f196d332e0358bbe99931f142354cc5803a5262619d0b506da41da616c0471d0e186411a48b39166421c1f0908291ab23549844b0d8e3e05543b24b09961209e413f90e29613450c13a90f491471db4625486790ce2ef41f98aec90cf219c4518c470eee3122451c8a3233d23ce2e487629147219c3bb83f31639219e4338b0f07e630ca433c1c5198a228c0d88b09188e23cc478876f18962c3441c8c452816216c6138a7110ce496a586c3fd18592c260e283f311472c445848cc516222c6c20d88a3147e0fb414f876f161a043c58f883910561c7ca058469163248740fe8b15106253bc58b4b0987e22c22451ccc91146229442d876f163d33261f68b0c998b331458d877b162533166628cc787e6311a662c3f30ef630fa4accc5f259e183a470c4890ab920c6358890101a2226416c91e513ee25620d7c5190a361adc07081af0eb5159e3ca8799021e20c42b381c6857f05ac15f837e881f103c4708cc5083210946004cc5a6c22fe2661cb0f07a62dba660c5b50e3e4b6265fc581235e497263fd371121a1d2a630cc6525de3b6261ac5a30fee1e849b484b086ef0ddc7264c17982e047c0938f02982f3c7c08e900097df425479481211f5d0eee1dd8a73239e29f21ddc3bb186a0f0c62a43bb8776473c61d4be98b56163a5ebc5d90b924ffc3004b938e0e493a040c74f0ea2491c0404949a90a25245f748d58e9e1cac734923d0cc6095c00b818911a92c8e20c8be895ab0844109832095031d3c3a88c169293106c20f8cd0925f504c9ed492d8eee2ac2477c0e311dd1ebe3d78840911f513c4a448818eee284a385c15702a22b521e7c00d269105560aa83f302aa31f41e783fd1a290d0e2d58342879f05541fe85c9079e34843858aa9129a2202385c3cf1a421c2c68e92fd11031ddc68f470b879e34840aa85c90eee347c6e9924b11010f3e497892d02aa1d3c38f8f17296e2aa43858d1d111e0f3c68f488f8b92374c8dd888197e21eb450743cf8e3e24b43a7892f1e2e52dc55481550e1634740a9888117e210dc4698add141e1b2c1e78d1a91031c7c496874f125e3c5ca5b8aa92816334c5408881185a4dc4447890a950306c40a9892f125a1d3c92086cb1a3621aca2393b51a31220656e923d08063144687470b8e3e24b43a7892f22190d0e31f87010e8505560aa83430e1629245be88b7116a1d3c3bb8bd716fd1c2e3a7870b07da22b44578bd707da0d0c65c8b5c8e170554341c3ed14890d0e1a181550b92253452283ed14910d0e63e8343171a055452585c90d061ddc2ff8b8a8d072e342d983578eee2e2a1a1cc7d02aa292c45d88b90e9e2f5a0aacc7d068605541ab8c7f171622ec45c871f031a1d3c2ec85c90d062e0c385874b0e8a16ac0b58b890e224f4c5c986490a5e13ec5c2470b98fa0d0c0aa88bb117231821a1c35702aa0d0c1f68c7f16f90d0e385815506ae22045b18a4116f616ac1a148e78a524e221a1c8b7116a0d0a440c70b116e22d40aa83570e3e1d3c2ec8431247a2a049f88e6916ea2dec331925727a630ac294857928062de2385c3ed06ad0f3e29692b086af2d440aa874f115e22b478b83f128ae2c8a1a1c71f0e9e411a0aacc7d0e9e32ec0aa8b51115a22bc5a98b5f16ba374c57983570e5610c41a183d71cd2) (ReplayFast.packedGroup 6 0x1a0437443e78dae22341f38d7a9187091471b92dd0cee1a041a7863305523a0a446c7790daf0784233c3f31ab91006073951a83c31b5c0f084671602100491b8bb311861dbc5d746d783c22ec44618be088cf07842008b7b08ce223436b8bb30ede2f345d7488d83c22dec2338401111a2bbc0fb8bae88cf119c4e381e108022ec44af8b6b02ee1c643bb876d175e2ecc0fb93211f722e549218ba692bf07845d884010eee1db45d794e117652316344821f23e11d5e10f8e750e6f51dc16a41e188020fcc0f08c891af107864b0895f08021d5c1da87370ede35f438f955d243a1adc3658d6503c235ca461cc890801119e63a84018802119c46181f11ba62ecc98b88c4918710044618b7a918b1db45d848c388022c040da8757076a29440b9846715ce271c6538ba71f722ecc3b6937717621ecc3d08c7708ce16c44e3840114a2230c4628757076a2e54035853118de31fc58c8095158e3d6a573c401160206d4528817308ce1d5c1da81f9249632bc990926d0b922ec45ca857b0eda2ecc7dc92970eca1d8c5d39059168e100c35b942095c3149c8144ac784e63ce233fc6af0cfe1ba24c3c00b2a1d1006233840103e2374c1f98d7d0eda4c5c6bd4401930e119c3ab83b515ce2d6c2d88caf138e0fcc4af8961158e301c0b98ae12662171c2008d3b0e3610a40b383fd07fe06bc35b8d1d039e1624636864d8d521b92200c467195e271c3ab83b524422a0c6b28c450c9a02542988400995714c41c74b5b8eda0fcc6bd4ae788ce1d5c1da83f3130e2b1c6038d7d1f722b846b989c703f2492c990926d0b9235942bd92970922148c7708ce895c3261c6038ca71ae5261e0d881b3180d119e3ab83b508ce2ebc5bd8a5115ce1dbc5d9940b168e3b4c58083ed108a2d6c2978cab1729119e573898707e62b1c2cf896112be1d5c1da876f1afa502c6dc871f08ce33a469d8ae1243a301c6b2852f0471328e9b99417108d2b9e66c87370eee3bb23abc757194633723abc757285a33724c3c3f31af11c463a2871d0e21233634486e691130394248852b27711d5e66e81f903e22b9c8cc859124c6271c9748889119a1d5c4c34ae7a33215e497485e309a24c64572d1b90d9e38a487493af0d623082466cdb50eda36ca3abc8cd1b9a35ec5728dc708464ddc0da81730ead23363b68ae713ea3722444ccdd24c607e44e381f125d213744448fb91b5e301c1f988cc9b5f3b3c76d8daf1af63bb61f98bb09db729441f98ac69d9f2e541f98d649b5f27d45d383f31ae5337626e888919b335e41f98bae98470f048c34c218dd213ec66c850095032a0466e49efa97e4e524c3cc230eda3082466cbaf03e22c02444c3b5111236bc4c38edb1d9e2334446c9ef11193b6e4668ecf111a1b5e5b588c3118a1b5c3078c5f28e2216c5a394d905f22c64a698b5a9d9f230c4628ecf0ede2ecc6dc88cc9d9f2dac76788cd1da7230c462888d086e1c52767ca5111862314580876f07da4e143bb8bb316b6043c5d892c3105615e42da92eb10da2e542948ba69d8b060407f81e29c7700341594c8d8d622404a5586e893df16e4a2789ef19192bbe95986890b72279c5774dc18896118a6dfc43308c536f60fe84689b7310c438a4daf87e622226c9c43703f922264448b7a930f1dec5c448cd8eee2ec2444c889119a25844af876f1afa1b34aae8d7b130e1df46ae49878ede261c6be4d6d82aa4e524c3d40b0e6d233644489870e6e233460392370ede35f2466c8cd130d323621885b927ee2c32466c1b119d2233439b896112be16e4391922113ce4e7c6158d6527b235f464689c703e62bba646d4012a01233639b8ce91a7610940bb81b112c2257c2dc89e70ede35f462f88cd0e3e5574343925727561adc6b28c8d1ae5020e11280828d4f1a9c93e4d4f81a638ea041c083051d34ce9f783a88a4314840394d01a3ca2262631c6330d663b4a486c687243a24343a2488d8ede2eca444c987111a1cdc4b0895f08ce1dbc4448d7c983b1ac4370488d911a0ed25cfc10500e522364c3876f08ce22344af8d7d12c21cdc570c43725c9262692e921c930f1dec6ae488d8e6e1dbc2338d7d0e3e502c69d895f16f6301c563896119d24874961859f047235942bc852910da35ca39bc7771af5119e5bd83fd1a390ed62338dc1076a1dbc6de44679ada119c6df873715c226244c383ed10b634ca39bc73707da34ca39bc737183a3b6c6c984671b7e1c7c1da8dbd1312261ca0592c3243a34042bc8daf108a14a46dc86cb2756176428c4737876a36f439b87771b7d1cde76d8d93086e26244c38715a5ca2c32233c3b50eee36f21dac3b5183a3b6c6c98dd303e237043b693171b7d0ed61da8ae11d9e32246c943b5876a271c7678d9303f205cc2f784672642100c6d785a30e2a36fc3b68dc11f7210c45cf8db91a9e4f1424883c30e32223238acecf1b260ed465789c6876b05cc4c489870e2a36e47dc8dc10e6e36bc035876d1b7e16c45cf83b51a02038c9f687b30f6a1e843cc888b18c631fe3448c7e98c7318c19681c102510ed638a8db91d9e3ee46e087371b5e1db46df93310b8e52b45cf81b1262e16c403585a3031a26244c386cf282a2c9c372851901c21a242c4913118c60f2c3a38d330dfa0ffc1da47378e2a36e47dc8dc12a4e2e7c35b81671a9e1db49108dbe8e2b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31a6634877718e1412e42d81fc98e31db46384fad856a0352731c64b0e89372e2e4922c95571c2c5554a6b8b964e82277c4ef2361277632087448f131e247d6499f94d627744cf4db787920f141e58ad8878f372c1e3466f8af653da329c6530c6e19bca2692048f1350dc3b88db68ce31e243384be98a722fa23b4c9f10bea398c3b4857b1d01405680a84751b950e8e2d383a29fc71de43b88bb8921f3f8c3bc890ea0932dc43b78b6c8eeb23443ba88baa08f393471d8baea08b295c0358b9aa087068c0cf858ea04b083c6dc4ee98df61fba197d0251dd20cbc19589b29b2751c46c9503fa56607f281ccb4d206b1dbc5a450318eda2732816cb1d0eda2c7a812cb3f16260cb44df4fc1a85a06748cc435786ae1de47e042ad856a0ab2810c5b513cd40567d68475078d40363b78da0a01717dca905005a646079232fc65f0db53fde00a82ae9fdb0d3c1d54fe98cae19043474fe3945e1db451640eb90361a7c4fb80ea9fb70a4433191f09e7b3cf414b4f9fa3460eaa6becd7d1f3d3f5e5788f97136d3f063bd8bb48b774c642bc9198818f16ec4e440c58eee2d2a000c0c50002031a21dc43b1cc52086057882092c307ac4b04fada86e362a7d2ca530ede295a3c1c7831d731dec75c4f9f9b321dbc6ca4145828a1ddca24435786ae2e327ced2fd0095337e4e587771391253e5c6876d171d1f7e16c894e8f93024404a85b919bd0cde2d8874a840707641014005866e1f7c3ed87c906920012028c05105d6481a6fdc7711399122624f848890430c3482847cd80a21f344104ccb938211d44e34c07936628fc0358b14959f10fc3668c0681b30ad406c4411959e37ec5c0841116c52b3e5b98b8f083a2d92206c0e7170d1016567840d167a101459d4acf96e62cfc20c8b6494cf299c203cacf080e10545c04acf967a102c5a6440d880e10345b1496182f62582539c6a1298d298e2e3932e9437286c03789e09347268c567806d14e528266658a6300da29624eeca0900de2772665c06919953e6ea1d8a54938b3e5c4e280e9136d3e5e07180e516893e1e23a8b749f072e9423a8b9a9eff1a644fb87f30565299e59f8b7308422e3a532ca6514ce11d45314f65899e207a75ec1b51d793d864fb92328ea71a843a94a2b9456304240fc5ef103e1ec4404922a9e9b0fe44ea80bb18213d1e01c95369e7b00e471c4f398c3254c2798cd2708ea3492513c2a7064a00ac18f49e381a204fa44bc43913c601bc513443980d601a46264161887205ec9078161112d1cb60738ee4849f1cb41274f27843e0a4a653c223194d3c2e36e8e669e0f088c0e740f580e603d46ee4a35817228d25c9c21f05211d463a885c911fa16b40b18b929e0300347804abb957211d455d4f0589a21b6a056c439074a02b25cfc4730a8902b6a448b9f015901d603a8140925702ec4954f0189aa43a2762c6af04562af24b0c9610c05225e0bd88969d5b3c043da489788723b121c9d16b07250f3e2d385e128b2035c1e788969ba301ac0368a70874f149c1d348e38072238a455c1b11155208632a88209a0b399c6e840cb819647821e2c44d078930ae3918c2a91d7149c4754c2d86ea30b2162c63705892e260f08b88990b1b1435f86cb00e618ca42bc6cb1a0a176475681ed10ad2f8e2a095028e431c8464247d39cce53c20dec52303790bf617e87d2966f148c9954b338a562cda2f4c5e917c6046c5994f038bc2169c16d82d50152410a285c72d0a15230e21c88c28d7b01ac295838e8a171624393934e8603142c18086bc9e0320347724d07a92a3b9260fc72508812fae6838beb01ce307a777c7071ddd100635c840097272e4c3194ee5899e3b9277fc43f0d9a03cc60346d7a4ae1daa369c6d7039d148623784710a41020604086d29ddb1c7c77687050df63bfa470d25111c13bfe38f815528213bd60aa93b08d4b1a9434685c725e6493a776c5ab0e024f92772c523267528063828a009dc3229c0af831927c5280694a8a009da749149b84dcb8ee2372a767c10528365052754c5ab0e0a541a5eec6b917b9280638289fd02c628048fd94a10e891206240855c9d4b14bc9c44dcba87a372a73ac47f0ab939961088213063d38de35881ce8c0b03cc30281ef0b9649b42be81dc9baf25843004d01920249846804dcd8a6216549574dc98bc64c7a6e3c4cd09f5370e2db8ee49b7349746364db58e421c742a64db3a7664e042424dafa352248a672cdaf1a82101c6724daf881a10146774a35817e28d26bec7710ef6370a6bdc901039d04c6298806d0261274693189d09aa71dc43bd8d5295d31dec5744d79847635ce7528e8121fd35968c18041003a035a69dc30b051d34ce21c83a9075a0d34126952a9463178c5184d1d820a4be2689c41508222a62674c72302fe34ca66ec4d71a613366365919c8d67165488c46ab8d661aaa653c6150d0247c2644c3f31afd31de9378f810a89311621f8326980f1da43b3858d1a250e0ea47838297c300e470a80d697bb039c1834bcd85aa32f416c4baf85aa3aa416c4ba785aa399252dceb1206a02242658a5a972b1b7495b933096d70fcc5644b5b8e8a19cc33e8f1724ae4d4a58cc8bd25c92b9e0a992c8958f495c9ca4a5180ce2a2a4b0c5cb03b915be26780e9277215bc9af495f9bae1ec2446c43f0c06172c5ee46d78d5e) (ReplayFast.packedGroup 6 0x167c3bb86cb07d634fc6bb81950a5a497a618c77707d6288a49cc1551cda220494b86cb0d7e1ddc6908cdb1a6a24e41f79543039e329c6184aef8086035a557c3fd0d1924b61fe814d155e10dc586892c955f17e455749f791ea234c37d48f5829a1e261fe8ebe8df70ff40a6868d8ede0fcc69145578e36109c97042ef87e62aa20a6c14d13061bec1778ee888731ac42ab88f50dfe1c1c2ec89f7190a1a32177c2ef087220e423344399d123b2c1778ea519521ac421c87030dfa32143e944398bf23a241fc820526e2330444b8f2c85df17e43c385f907f2081457782ef087235f463580bb105a46a42a3943d0e0a4dc47da8457130e4b5c0348f2e887317e41fc8aef05de08143588789287a1c149b8855708723cb23c4c6b10bf2054c8d992150f1146ce29a92b08df71bec0a68ee98eee3ac61fc83f31ac11bee7588983029a17dc37d871f117a3b2c6468ca91d4a20dc233c3f908cd3b161fc94c49d4b1c7c0a98cff243a37161fc83f31aad32a61fc83f31ab1323635880d1120232fc37482d92956371237dceb1130605342fb85f907f221fc4bd8c8d287a1c142d58c8125264dc422b8cbf1afa1bec3c48ea5287d1bee34386fb195132fe2d5853923622a3c45f85e5197e46bc6364c8d87f225ec43f85f90a82054c6468d7d19fe1e242da86870cfe1ba43548db892f71dbc4bd4c8d8d6203446468dc505b13ac60a68e8987f20fcc55f4aef8bf2368a30bc90108f620c20f6c6171d8905366df942903da05343bb89830ede23ec1f98dc9043e35049b8868915de05d438287911d6207826e4c76f1b0507b6a1485f7029a23ec3bb876f07e611a46258d4119de360c0f68175077e08ec51284a3065a35ac2da8d72829b0fcc0a646d784920c3c36b465384ca194a028c26900a106ee05381ba9b6f09746db43bd8a460ef2553c3c31b91013e08e804e90770f4441d43b1954e0ec21d1c5e10745101e1fc840691c704e44714b0183c22c0237dc71d0df5378e18b8e8892af1c7477446a58c2e1a92091c12312ad1fe629087f8997f161465f48d5886223525f1c4dd17c52f762138bdc9a0320f46804ddf9bbe378a328c2e50ca10ee61fc83b881ff041403980fe85a708a41c2804105a52bbe0a78153070a1c140f0456f8a4a15ba289c6b90a2506960f98aef08960692755c5a507ae3aaa8d8c6b101a229aa8cfd4b721a336d4868497791920fe44bb51698d1245a2796c0951e59465604a8f54a3272c1c1fc8c1aa31f1b0c37250d18b72279c3a294090dc10ea639383a89c5b05fc0ac834d1c591a9e37286e70ce61a9a211c5290ffa4724975440b8816108a342c7030d093d0e008801310b5382688790d104f23d0a48bc2131926213a478c91711e12d6e3958b5b252a38224f7d48313dd46263a286fd0e0645f664286e69d63019c9814bd190360b5a265c5a901123ac434584cb1e4d120629c85ad02c612045e8517b8d521fd22b9c1750e3215ca8b5c4d71aed45a67ed86e6a0ff0a04133907e98a74a5c56a85c918a512062d48480a2bf1ddc5be515d8eee2dfa8adc4cf28e539d63bb8aca99431b2c3b04ad58d9a10d456a8a958d9a4a5c21a8a95010217246504d098b5239d2661c3ed1445250e2e488888f473ee40398942877b11d468443b999860ee41de8b1c8a23039c29383c31bca1e743d187e9100e1e646e4851105d604ba552d2fd03c116fe40b85bf154944be8978c0700da29328a1d2351dc61ba28a0c3bf00de211ca0b8198a26b16548ea51319eee4ce48b8512f831a01a460351298ee22e9288cd2fd1b492aae2a083f902a62aaa501c16b0e1a280a684c4911a1144564fa8b9aa2274bf486d488588024d744425111836a2dca2dec4910b4217bc0bb87190b7a4d0a886c7790eda306a882cadb0eda2b623f3c7710ef22baa181c7e70605440e3b68b60a1f707c4a164b3396662c1a87ac76d160d27ee248806b0a5627ea7f1c3f91fc5015e02b808e9ccb0164049405780ae016c8de41938b32054c0c94a279cca289c01350f38bc2156a580cc1507f22c02878c3f915ed352e50c83f913790ede5b08a5702d6280a1d8c3b7076120ee0c6883b077e352a3f1c1b118011436247850c8847108c2108be68c133c7c84b827d20d50c0e30483031a9918263f186089a17060468546098c122fe26e4c71925a90ea61a783a8819b13540668dc8a1d7430c84e81271e5d3bce08f81251de5439e0918f8ca1cb20ec1dd50e3882e2bc2300c6010b1624a286dc3e71711027e5cc806f14a9013e027809ea1b3127c34750d5a02a35f2864c6152191434e32382d10d69036e16880da994315ec65050cf80b24acc2dc89e704b1262682c8988a19b1abc06d5015a02a1e22865c03d0279432630f86b49d730fe475c4aaf95661dbc55750b5a0b22b1a850c5790b124cda4bac975118d06ee1b281baa10f38c49224e6f812a39bc2da803f0981414602d84c08df716ac37d874292eb0fe44ba47f58c764142166c2cd0c761a243fa5077917a4d5a82dc713011d2cae01e8b2a904b1a2441247618a321d8424c93eaa0a30e5482850598c8649c2744c1351d1138ce3768e329d1301740ec8e889fef185430b8ff704ad2caea58874a85fb2cac17e505780164322829c689052137562cd8dd4a0a3387c3b1468d8ec61a341ca504f80ae46ca638c03d1c99)) (q (ReplayFast.packedGroup 6 0x5d438c84e68d3b007c008820f042639e406b86b105a91a3656594a715351a0e34686a50d3a1a0a36ac3ed16c11a965248b6314822d42346c68d13791a764a083ed15e51a361f689b88ccf2d3411d8b70831707843d985e10315185e9bb81731c8d18264e68b7114ae05dc72245e596fe16f63b68b808b3300640a2456f87e615766c0876d1afd156e1f98a208ab30fcc69e453b9362272c4de9425137112764dd832d1675120e5be83ed16b912065818b6d16fa2d74a128bb488f70ff41f98d1e849f18241278f19050641ca22dc76d17e511560b98069065a038c09787950f2e043c3d093ed1be22ee221cc3fd15661db45584359978e1db45e44347a5d21ac42f18c210dca379c34e8f0485b329f43b68a7e85af03942de4277a2062d7a0b7c15302dd09d62cc9280825701a4095424f8c1209dc13a8f2a83e72db458194a71691062e93a87a118de2e620aac9af0eda26b2065c35921dd008e27d85e709f900661f9814d0032032c633401987e6006406588f480330fcc011821b049e058c71880cb0032055463a82d718a622f43bb8a2305b213a42cd845480470fcc10d824f02aa4a0c0f981630b5a4b140bf85390bea23f4395843111ae46d41d487c50046095c35d8347070a1c1c0c5402382fe0ea40b18e310b5a17d429c87c50ea2528c962872b236a23f40118dfd0db21c1c68484810121093e1f9824f0196006421c82d71cea086c2cf81730eee259c4b48d3f15aa33b421282391baa149422ad16b1ad110e6a11824e85af1ddc6b8424f87e6055637d80cb87e6086c06585ab003205340aa88db11ba4b420aac21b10722c3420181551cda4e5438f85670b5614e40d888bd27561b1444882d7049e2564a38921d041e255447842d787fa333468c85251a35093e54d8ac30ade2b12065c3f3125a086c3828939019616ac00c814d26e2255c41b87451d1619f4343855923ce17242ae81650466118c225815f1cce36e46da82a90d49032e5578c8104350066127801907e623d200cc3f305ae093c065821b029a10e40aa93950d6e116c2f285f502aa4cf438f80192756256c4ac443987e6093c49642d7829a0fcc633814d07e6237446d824f04361dbc60689590031093e06585f9029a086c089824f13061dbc3bb83f312ce25a46c18c0b28462b5469f8ced087237a4a008d68849f17942ad8dbc831717d471884310e561f8446b92c5236a199c36a849c8197093c0c580cb043617940a6877705ae17d40aa933d08aa2564661888088ab21cc1f6887685af1dbc0c5824f0ece0fac512424f8316260c06581f301a21ac44808a8f13c6451490b8bd08317086c06589fd18ea1ddc1f98a228197062c0658777049e30c4509424f8ede062c065821b029a00641f98a24803324140aa871f1cda4eac00c40cb93061ac410d85e501a224048d88a8f019614ec6e592db0a02120c23d86b70b9a1334269824f0eee0b5c1fe8d2085af1ddca6f84550b3614a49c58d54849f379c2d58a89242e0b5c1098e0310664974a3586f8831705342fc8dbd0436260c1f980d1000639e430b853b197e2a5437d4023849e3b2200ccd6d0d8a1c7c45f85f50bca1a3400c8023230a062c3e7849d17d11a366b685ab1dda51ac8fe445587da34c216ccced1ae252cc69f422b85b60b6411584548b27005c647421b87fa086a2b3c4351619086e10d8aa902ae07842c987770ace055473692970d1a1ebc6908d0f19a6317c11c86870a6a345a3d7c1571552086c2b3868d029a055494b88bd1cda1ddc0f0894913d61fe466d893729be1ebc66e47f982aa4a5c0c68c5f0e3e224c34393ab0f5e34ba346c14d1599159e346821b84362aa217cc32d1af1086e0ab81e10b2605343b7877713060fcc3fc81b10ace25ac50f82f919da34fc21294b3047227ac6b885351aee086c6b442f982ae044c0a685f90b72317c4f388bd118a3d0c42d886705f200641078213194a24f448f832d047620945e7910892d7055c3b7898307e605343bb87f90362159c0f085930df625ac4b68d4102ee118c201844b196e467c29a86871ad5159ea0c94230df633bc391922101c64e7c6b58c4b0a6a01b41968567025d1fe66068c0b11b6237442d42298a9a08ac114815f0c661fe41548e8305b2093493b4bdd87e62fda566c3f317e12aa60ab85f9029a044c6de4a0f807a00ec1c248f587fa1ddc690415791ea07841f9815715520ff45074aa983c231d41fe8b31155123d60f083f302ae23d4566877714452b3663a877716622b2a47ac8f503c20fcc0ab814d0bf222f45668877209611a2566c71f243a502c0f08c75130620c45988ac30f122b02496c3fd125923d60f083f302ae23d463a876f16622b320abc14d13a61dbc6068bdd17e205540ab8e6d1cfa2fdc40c8785270e31d452f4bdd829a2f74633c77718152f760a6876f181a17d446e88db10b61c7c52f921d02a6300c67f8c05191a260a3c4d4ef2356248a0a6c14d07e61ca41fc87771ac105361f9872917ba0fe46b1895312a2053442d878897bb1d541f9872907f2319a500ca010f0d27de5ee92890aad04c619681309273085495247378e6e0b6a496c76f1a4523d63b78a248ecf1dbc50a472986f2053237dc5f922563722296c03d215506563108cd11d15053647a814d0df610dc5868155125a27dc73694310ece1ca439289391862) (ReplayFast.packedGroup 6 0xc1e0a9854726060d6c40842f988d205f40f8812905f210dc183456587e61bea21bd2fd02f90be60be846308d207c417c844b03ee04a421989d1012a498c18283f315862b046e88caa88670fcc8f742f982fa11a40f8812905f24bf4183c1e116622b9c5ee42f988d205f40f881f702523ee450f88bd08c6100c34e85f1060e16c493189d11bb64b1c04a8eed276619ac0f082f90f5d0c1e18383f314bd0c1e18383f315690c1e0d892ed0f661fac1f9868c860b0fcc4d042f9860a0be452e8a6514120cb47ac42f983620be2182ca9915722aec196806d1eb10be64f38255012a09c433592ed0f661fdc17c8a9f1542267c6e642f993ce095404a832d04760be479f83b300da0c1c556417d88d205f40fe88fb08d204a40be81fd0aca1ca42fb843708c610cc506855b0ab20fcc5648d81060a164465144378e5210dc586883903c215641f98ae715911596094846902fa07f439494290add0c165648d3d19d60efc17c417d825211a40f4817d070e0064182888f0b72281491089e7093a000c37e941910aa15342ad83f319d6224c6b3832d00da407c4488f5e860b04a418280190add05f609480190ab211a409481e9003205f4234812903d20c1400c856f0b7237042b2869d07e636044b28167233e1adc33e864d1b711596094849d803211ea1d1c74504e231c442c4307865a038c11d91072012442c354893b24890c1623481e90252508c00c8a1f117a0c142dc869d258611ea182c01902fa006420f818b836215641f992ed19d635fc3d987eb294d05f61f98c08825311a40c5830702fa07dc0f8830513a2025493185b10e461d2c335941907461274034812915ee2bec57e934507da07846408af2825301a42d889d124c61c8c3a5866b10de30aca0c81730aca16f49bb87b30f6a1e843cc812916822d0c2d19345242207846408b38825316c419680e31e1204a449d8e29016e3d7ca1a86a9204a39322decb3d16ee2dd419680e30b7a4fb22b2cb81169a2e6c5d29227065a038c2de449d9492290c51e8a4f149a489c19680e30a6201b486b43a3933226c44e689c3138226f40b9806f0b464ddc3d887b323521e84491921103c232044dc430588d205f40f881f7060e062c4e88565012a16c44f39263060a0e8c5238b6916ce01a465543a388c627442b284030b62279c34e9263074601a41df8f731ede1aa424e860903c21a0c4a088a1248918262d889e71206255c2a6449d96ee32ac5ba43a3949e2934298806d071d0c1604a8255060a0e8c57a849d1676291c5b48b6702e6038c9f680690b7b14c486b43a384e219ac2de8069077e3d04484823b07462d045a1934503c116f65218a4d065a08ec0368f3e8acb26644d889cd13762704a1c83bf00de168c0cc879d021e4ddc4de44df8daa0fb45be417d860e062c23484630d3a100c0be941911f61c8c91081fd0b7206b40639039065a137c5818483172e038c0018c6d00da1aa4759901f1ebe38a43e444df865a1dbc5838b9b01c601b429a887d025d05f6183869d0316118c234817d03fa17dc2198a0d018e0cb47d28069035a137c5db8b6d194615941df85911ae5137e3b78b71077e24348ca417d8b7a062c18385b913ce1a7423181ad09be0c2c23c825902fa06ac30b8e91254e18246da916f04fe3e1230bcbd305aa1ac44c34609a54e36d48ac44df8b72279c34e81ad09be185c30484828c2f16e44f3869d0daa182637e92450a9a463a2dec18b060e16e44f3869d018e095481c832d209215942de9059220d16f60d690ff220e0ecc3548db9104d1596333823b2069137e9538db522de4564133911a860f508c0c5871f060e16c43a58ddb08d207c40fb8a1f0bea32cc34e84559e2e2e54961862703e50c1e2348307285207f2183ca1f0316183c62f869d117a3c5c9ab885b0c4e1b740f9d0471579062e23481f3028a07dc0f8846308063e6c0c59419060e272c5bf8bb916962c1403485ed065a115471f80e3036a1ec43da92fd0f3207841a381291c0a137c5d143078b7a40c487a8617117d062e7cd814528720c1c4e58b7f16de2c141df93851282062a183c5bd206243d430b8608860b15945b841f3a84607cc50f846903e207dc451846308060c147dc8c9f060e1d445b78b4b17d60efc19690168ea350e46f8879d021e1fa414f8af50ea22bc2183cb7f167a2bdc1eb832d01c6405a182ca4914aa291c5218825147907cea118469143e50a434e8463114607f41828b7d03e62ed2182c403117a17d43bb80c516de2c146f4832d0476038c3da810f0fb220ac183830510821adc14c8b9913e216dc26b8e81193e442220fc41f1812107c67584251a7922fe5a68b07177223bc5c0456594ae2d345838667077e10946f487b30f421fac2b29372914726f44d889bb136e272c0da8876912733ac51080e318111b563b786d51701224670a8e96910303844b0487390e62d8a43bc719184521ce9138b3a909309bc83c483394e227846218c9918811bee605876d1819157637d855c904b529c07195508ff3053c63c47ed996212023f0c3ed16ad1f3e69e8c0918a22b2220fc7cf17f6107c67147cf88362c8a0f9cb0316da2d240f987ed0fd21edc42494d71be603840748b9719b22ea23e2c8a318911ebe4d289a91026269a3b9c3a31e051d9e5c0877316fd1d4611d8aa68e0f348c3b68d208db3))) (q (q (ReplayFast.packedGroup 6 0x219c586955b07461b7435f801907360de40f9825e86f30f2c1d98a4686830de41a0835b08f50e6e63a802486f300641a0c35b06820da650f814486b7321c012434186822ed41ad94232891056e5da80250b4a1684529815b172d0d6e1a08481004a234c0a2425fa22e451c12f826904d643dc7b9895d22d90d060a288d5004a234c3f68cb8860f2e642978ba2838746a43d481c309c21512182c1b126fe50aa177c4630806219c1f987ce85b30da41b6836f06c2410216acfd71f2e039c57f42d3939e26cc598899a857f038c15f87391c5e403c80e8f7f05be2f6215fce2305ea3dfc5ec42b39ec60d9c79b427591a2086c4ca419580d624620b1d3710d12087c37e8ee1114e0a44370831704921aa42908ed2825f087c097413180d60c1a097c34106f9009609792fd004904a67b082b2804b009409781290262087c234942308c62a0c0fb941902c639ac0f6834719f252441598b3482c70e141bf82bf073a0e6c1cc803b23b904c60f08025025e04a42349423150607dc0f8816307fa10e40988b3108b5058e386816305b21db465641319a6e2fd43d58a14804b04bc97e81290262087c097846908c607dc0f88dd9032a16c41828025291e524413a844b05a60b544e8934a85ab1bf42d8821f0be21e44147873f061632cc73b82d50d5645fa13aca1f0e3e2a2c389934a804b16c4182868508d207c40fb8463043e0df446c8351003a003c012863304ea112c1548e7705aa1aac06b4275801e005c50f871f20b62a2a0cac129025e118c201813108d207c40fb81e1032a287c177814f04ea10cc598856484eb3e6ca1c85e504ea46fc408810f053e2c141e18af485a7087c15f82d3007634ea177c21f11b233e42c3801d001e3a6454841958252087c0ca846903ee47c42c3948f15160b6e345934a84ef2d8c1e18b7e844717bc75e829e826304bc094846908c607dc0f8813105b6240c13b844b04461cea13bc27702510b6e098812f0b6204a423481f108c60b6c22586890e760be430d822285b704a4098812f04ef1c7c39d4131825e4bf40978469026207dc16d8276826304bc97e812f143e118c23481f103ee07843868fb9193e0d6c177813115e629145a78b5f1672038c1e1902686b707841fe835987da1a92177c3f305de2cc45f8427784ee0fcc38343058cf6317217cc7110e950b6e38681e107fa058c7cd876d14822dba16cc1630eda2d7a0fed1e509f60b448744163876e2ee2097c12f11f636f40b1812f0e464e7c094412f825e36fc097812905b2087c0b183790d1223143c888b120424d2c047800f11b104be6de82d902c607f4097801902520fcc344939f0d3a259486841fd9b8204a416c812f0032058c38f84690d0a1c4c0fe8c5f0c1e19ec38f855b07e6258c4b28c091ace491492b8ac7036222243688d7484471c7434488a71b6a52ec370822306320a420b1c12f003215bca14812f003215bca1181631b7907266048ac9036216949244163825e006464482d9143e22f409481ed08c6100c773869d025e006410f855b0ab20fcc38c8c091126359c0d88177039216843d887b5125e46a43cc8d7505b6514c0b18d6f11b2517c00b8a5085b707843fc8cf885b31274097c129025e087c16c868908c611a43c8829100b223343eb88fb207d04be09782db09be2d7216dc12f0da90b660a2812f825217d4a118a1f05b211a4231821f0d3a50a40fe8d93117a337c77382db172e2db45818b7d176a53ac0978ba90f62514c36591a9174227c477581e102c616b446c8017001e05e4a30875722f62e4a16dc777160a2e64a00812e85b350a4a11812905b251c46de42d9997612020bec38502960dfa098c53b137504be4398de9270a2cf2094c131025211a40be81f703e204bc17c81e1060a2cc41f98a70825f04bc098942302520fcc3e2417d826204a400c8cc6826304bca0c812f284604a458f89b308d22c2c09881f703e228fc5768173205a4fb493189d105f21ec458b8b151b5e0782098c129025e508c27c412f825211a40be81f703e204bc09882d9187a29bc5dd876d166230ec17c81e085b311a4094817d03ee07c4097813108c6100c16c926313a20b6c0ba82f903c2054c59889cf17822efc6a88f8111150be64e892630d3a18243b942db94b2266c53b8a7502ee02ec5ed853107fa053c9e08a6d066a078216cc35905b22cc455241318d3a3ee450f88bd02620b6c4ef8a6f177630e461d8b3113ea07849698c3685b71a7450f88bd02620b6c17c830587e62ef217ccfb91662078496983f318920f0c41942db9f7229f452c8a71133629e4a7584e914ea4ba453b412f82fa118c201846903e207dc09489b3161e28fc576817505b62c7c816926313a216c458b8095180e2c544f38531071e14c4587871b161609549f680e30f6a1ee43cc8865025e1d6c1758f4485b72bb451f88a513661a747dc8a1f162204344e28131163a16941e19545202e049c811417d825205f416d8729198d0b6e094886682fb13e4a14886682631c7c2d88ddb08aa1d2a094c17d05f25064a1192fd068e078423481f102520b6c598856513a2151c40b879907e630144e98be50262300a16dc2f902fa11a4094942303ee10cc2d8926313a21c8c3a5866b05b6078418283f315862b046e8934485b716c4391874b13a2498c34e85e1190218245ea83cf05b5) (ReplayFast.packedGroup 6 0xc26009884e84f7004c31940278026009a132c27b04ca3f1a17dc2b91e650ade5b683ef1a790abe185825684eb0c2c7fb40c587fe03120adc00302b6073a11dc0030d69080e60883f915f907a62058cfd1835070e8b3836d21f106b61e483c518a90696186813a82af1cac1088215087a061c1d7407382ae0fe4039823b07da22d20abc07311720ff449840d58426083c73c8bca80e701cc00183fb039d007e00181cf0c56084c1078011003e18747db8e1b01aa1ad2039c003130622b2010c0130426324a00dcb3907f23352009c07308e211bc00d80132806249a00dc01b00e611c42378013034a264a009d2fd0026055c0398fb906f1004e0e1815700e6004c0108fb9035a000c0f4835b01ab170406a41e980361c5c4c541c382ae18b400d861b0e1201cc238862908de13747dc81ad0006073c35a8e1722760ae48ac41ad803623dc4bc415782ae006c039847108de1ddc0d2c76f2806265a0abc01b132622f449340f588064c24207401b803622f46ee80f501c2055caac9263195e4bf41bc8971112a25f446f88bb12e617b40d8932d032b070c3d84157803622f40898195034a06340d68bc50006073c72a81e9120a055c1ff88c8835b06940c68195117a25f40018e5504ea24140f441a5832a11bc039801b23a222f407a81ad113e06944be41ad88de01cc00d91d105f622f407a85f308e21dbc44e88e910aa10ac4a58309119205dc0d881ae82af055c0d641e9800618a430d948d0d6a1f7a0cac44d06b1006e157820312ee0adc0f48013003626140478369055e01cc2368fb924c64bf41bc896f12e2182c0ca437987f2326a15bc2af056d080e157887f0bf207a44c282af00e618b4318846f0c3621b4642852115ba080c3bd887086d30abc0f4889507f2220a1a0c4a71ef10ade43483f910f50abe0398341079a118c314800300420abc00980d5039e07a4311861b003610bc12d8ddd130a07640478bdf04660ada0f4c1e90006073c1ff81e90006073c1f888b683d307a445d83f312a507a60f4931706b31dec4bb41e986b2251c0f581e912ee05343ba435986b20f321adc46d08e254321acc07306831b3c733430992961c6c4ca4307859e4bfa179d16706de417a10fc21f17ca33bc20b8ce6843f087c20982f2843f303420a8c0083c708140f1421ba3ae087c1fc821a85df36541fc8ba0853f35841fc8b7e847724c41fc88ac843f2c4c1f28b1084370fac61f41f3a1320ae484641c9a0ea0b0c84c418b858244820b1c003039e1dbc0b1898307e22e020b1c003039e10c41d2801907e2457445b871482b73efc1ee8e1a825f42441418f22818b0fec1f88b50813f3efc3bf8e1a804b167c2cd8a4c8007000c0f9835b004a027c0628465025e31d464081e107e62b245988c08825f0314a11809f00060d6c2b740c5813e000c0f9835b004a03142318c75152604bc225816310ce15645b58175077e056a097c02503e603145498c75013e000c1ad8a1f107204bc17781e082b707cc93481e10e0a16ac4ab893925261d148b78f0b0a99031604f800306b6031450f856e818b0094549800306b6107c0ad818d013e07cc2ac83f302ea35fc60493c50e320f0c0e4818b018a1eca0adc00306b6027c0128c7516d5027e00181f306b6009446488c7013e1194581815b08c631d44868c81085a294c5cb883103c22df45a48e3f0b462e843d884752352150a0adc35b013e508c0a2409f804a2a4c001835b16da231c46481f3004a2c0c0bb809f08c631d44868a53172e168c0ad940b02c62edc58d8b7d077e0e720adc35b0006009463a8a53118e23244868b970b462db40bb812f16360efc03781990f3a043c9c28b7c825f087c0f9409f86b60da4001835b02b62ed45a4835b00062c0c5b68b7d083606d438c817703e6009463a8a53270a0f0c0974003804a2a4c0f98025013e1dbc001942319025064910821b03c220c45cd87891749000e00c876f03e6009404f8c7508c60d6c001844b119e2dc47d28cb502c6243427c83bf06f1000e0f98025013e31d42318003143e22f441c871f03da07846ec921d258632342bc823b053e2bf43c48afa853f14dc45e8403053e1e245bb8b4304462114266852928062e7214fc40316822dd45c88223108a226c2668ca0847729343c48a4e843f087c8b4412f8f6621448c380c58fd6053c0978866813f027ca118358813f0d641cd8025003207cc1ad8a1f117a118c20180c50eee457452a8b0516de4ff42cf8845013e219c10f834111320c1a04fca55053e1ed43ec87b30fd61e84465823b077e0e448d2819907c615ac04f822309ae2eac074850906110d661ad85988683087c44c84cb1c2507ce0f9835b068207cc1ad83fd090507ce00c835906b6209c1ac839b148a22b445781f306b600944698a1f15e62d4459c88450eee2d7c6b68a89121a1b2c3588b551c221f821acc35900321b521acc1f307461a2445388bd26e23bb40f080190736508c1ac43a380320d6c0a2802500320d6c46994230fd907ce1ad81f3068207cc1ad83ed07fa2df21cec06f23210d0623d8b5c83e70d040f980190ace1b521bccb07173605cc03787d10a5e476a12fc175228107ce00c86d5004a0d041ad88d311aa219c5868d6d2ab60e8c335871f243a1b2c00c839b03e629145aa8b5900de108a0f9c025068235b41ad88d311aa)) (q (ReplayFast.packedGroup 6 0x15c41fc877114ae2e945d9904517363e0c3d3853116c23dec20b80948c2714c489845e5a662171c97e9263275a1a1c2498c951c4e0bc43698e6e8a5b3ee47f143d587f20f5224cc11d071e04643d78f0881071b3c041820c88db0e3c1aacf0d023e3d5208ec11d08d906b60d6893e868b3cdc1618f5485b731342988c4e810703dc2f28083013e1a6436782db0c762c9a04fcfbf013e54bc02292be85b716ec2ac86e484371a64081c63b0ab1020e2f28105061a0c4407b81030d9e3ee410980030552020c98b85b1241a07ec97e86e520a6153420f8ce900060c0c75f821b0a5a092e9468e0904ce40aa041c2a90bca0c343678213068a020c30086770521020e082824b068a1794186831101ee040c36783550932020c41e8e5d051e0a4416d938c8107000c0fd86ab0cf6370c04181a11cfe4e3224cc619000638dc6fc9255146207ec37f952886ab12642dd861900063ee4181825d015e1dd45eb883d0e1a1be41aa800f01ae48a4309477580063ee4181825d03f6370c97e86e522861c342468612893315ec2c4941c84970d1415486cf0426092c300872706220c349bc84988c273fd48a690f922ea1dd48bc449986220c3436785190b8e14142ff424b8932092a300c3c904f61a04371424b8cee092a1a2c003020a0c3418880f70d9e084c1a286e50c2607ec2a684150a0a18041d646138a9a105474d4345868a17943678b2725fa549c174954f1d150d160018fb9020a0c0c18880f70d9e2c9c37280031c6e1234a93854d25fa121434794ad0b8e17fc2d98ea7012a0d122f2c0af0d9e0a8c37243459fde3d9c8b2892522c50a8e2f282e6841b147c531851c80130d243d28345041a002430982a28f9f029402e80268f931ebc66b80068f8b2e340a68da88f6b0fe45a147af99ae3bca115c65704551eae252807f1d0d193e6a4814d16c906b61af8db7035914b670a859306be14b4327837323b20b621b5cfaf059241c21b1c36306d5194e8a48fe121be194c88047a9893e024a3ccc3590ed51e46205874a8eff09cc7ae4775824a00c431c84e3040e4c543e083f90f1e000239dd43f1a91046608f81191df1047608e873a88db3e4409390e6843f1b7423641e983d2087a13ecb090eea09f486e477585062c223b9d0951f5e045c80347618ef60fe44e44757a0ee1b9a2b4c5eb0ad11d4626793268e933a24525473f96a20fe468a473b99ae3e4408a8fe48e6f357c1fc8b7c8e53452c15c91328e431c845c583e916f91c1e1ff87068e430fe41f98d5e8e2f09dc52447158086432a334c66904f51c4e34f86da8e23191c1198e368e130ffc3c1470787ee1bee1f88b728daf05649cb437b86f62ca498846d582e64c0a368c9ab05550ad615a8e3484eb0ad413a46bf856a3ce20fec2b5290d027e15a809e839f07f40e7469d8d3a073a35ad435039d1ac66a781ce89af135c0e74347868e073a357c737039d1aae70c81ce845308a40e740038006073a354c2b5219107b60f681ce8d4f0ad44f746a5a362073a346c2b51e8d11c623881ce88df11bc0e740cd819a073a341c2b5290119fe15a905680e30ad403841bb856a06ea33dcb93039d199e79381ce8c9b30740e7407580ea073a319ce77039d102e20581ce8c6334040e7419b856a066a316cbcd039d18a65d781ce8c4719fc0e7461b856a36c230bc2b52665183e15a8a968ac30ad42b0460b856a3a7a304c2b51c2d17e615a88868beb0ad49fd4237856a08da2f9c831039d0d9615a83648bcb0ad473d45878b0e073a2decbcf039d0f261e481ce8b5b0ad448845a5856a52fa059c2b50165167e44c81ce8b333adc0e7456f856a396203fc2b500fd0e2615a83888ad70ad4a4142f1856a0bc22b3c2b528fd129615a84a48acb0ad48cb42d185a2073a110c221039d0b2e16581ce859f0b3c0e740d381a6073a154c2a9039d0a9e15381ce84670ad4119422f856a08ba155c2b50555156e35481ce8ab30ad435a40dd856a0372158c2b50561153635781ce819303240e740cf819e073a29dd4fd0bfd034606881ce8027004c0e7452987ba1d22285c50b1fba0ae47e5450b858e0b0488e418f831e138627082c705723bda0c7c18f058e0b04285418f9d0e0ae47e6818f1f3114864d08a7100da2b02285d11f031e4132284cfe70582449a270c4e11df10afe1388003039e11a40fb81f905a6041c28483ef16162bb415f8b1c8a13309c62482bf177913861608f4889bf35fc1f78bb489bb45641638ffe84571a7c13d4013802608aa26bc01318c5040600981008453004c11444cd802634ca265c01316b5127600989168907004c36b448180261a9a23dc0131a1511c60098a2688df004c461446d80261fd2232c0132169116e009898888ab004c3b0444b8026421a21cc013204910de009947c8867004c7cf442f8026402a211c0132009107e0098db8882f004c76941618026058220ac0130a1501d600980748827004c776440b802636d21fdc0131d510fae0098c7e87cb004c38a43dd802649721e7c013150102060098080879b004c47243c98026153203bc01300ed0f160098720876f004c48543b3802623fa1d7c01326450e9600994ba8747004c70f439d8026468a0c2c01303090e6e009885a872b004c9614391802649120aec01302b90de6009928686d3004c78b435b80260e521acc01324ad) (q (ReplayFast.packedGroup 6 0x2c447558b7480cb46642d985e324ea086c04a81311f7215ec53d810d154a000c2be857925fa498c032868306ca460c0dd86ad076606620ddc00309f613542fa815a8333118446c4065a5fa178c2f88f0109fe13f42ec8e6d0ec61b741708065057d007e5528173233216cc9318fb90436178c93a81c50af629ec4e28003004616442ba85f108c6007c20184311da21ec43d991a90f42150c7398473029e06ec0c7806703320fc413b41bb8d1a19fc0dd8a8b054a17d426a84fa85b7071410d8fc0854b1ab427883cf074609963af86e684374bf42f192752496067c0d786fb25fa178c93a83ff033d07f61f88b7e835f1de493181ad87f22ffa0cfcd7b23ca167a098c0c5023304c493180030b3e04620cdc37321de05ac0a5946882334bf4974816b0e1a04641b983f918e504c690b81311c6e13fc65e86e88263485c0fe856709fd04660d6870d012a3dcc083c8971345008e2f180b30046041c05480451f59041e05985e30a02066c8cc85af0b4e3c0203dc05f020e4bf40148fb900f64c5c2d89263266207ac2e385cb02d604642c58589092615c40cf870b035e14740f286b70806086c09882648437418410d82a508ea0ff45c442a587fa2e12098c2a50262086e1fe8b82826314c45c28d9902622b420d7c49303b2145c0d7821b04c90a961da85311b1109961fe89be84370ff45c28531170506be82e90630eb20ff45c7419f82d62d4c5088d291a4e34947988aab0a62418208cc05f00f64c5c99885c70b8a16c42f882130c12146c0eb858f078a102c33e86e880f7017c08380291f7201ea083c083000607c410d407b823201ec3b683fd171901ee3b68d2a80bf017c2f1819d09a2000c8cc85790c11017e0148fb9020e06bc02f92fd1225017e0d78107005201ec02f8d97184a0ed203dcb8d184a2e2202fc05f020e0a9416d81af00f600a40418fb922324bf49598cf7182a369c4e38d890892338407180bb0a5901ee2d9802901063ee41098e2713a247d40cf81a100f6369476c891b08fe1d348ce84150dda4db20d7c2a50b66041c02f8029010615041e881af1c4e32546e189d123ea511403d861518aa095c5168c191b2e2e3467d804b123602ec0718f8b04ca3e4a0d7c3d1054a041c02f802901063ee41a58d9718222e146cc8cf3266206c421592b30b8e06bc6a1434b87a2041c02f80291f72084c1a59193171e28bc6d68d8f036202ec99893cb0b8e34b4a5692f10e8a4d341c8434b87a20a94083805f0052020c1a58a0713aa26fc516842b03624cc495985c7142e06be978871b02ee06ba1a5c3d10a820a94083805f0052020c7dc834b15f22f9c60c8f4d181e28ac29892b308922fe421385e486970f442a082a5020e017c01480831f72164c67d8b3f19e202ec2988475256611241a585e5a2e24e9c7f945938a820f44152810700be00a40418fb901c610ac2c98b8d170614c423a92b3089240a48b88e29090d164e21580e30e7a1ec48d489231b8915ae1c887448a5b14c4814949b1fe50f4608380291f721db45e142f180aa008216dce5d054b041c01480831f7207ec98b883d21b60a946d68a2d1832365c5c68cfb15b210ac05d815306090a961528029020e07ec98b883d00be020c7dc82f107a20b6c0ce926d07ef171c8f442db83f60bc4057882123c63a5c7138bef04e20b6a1e8c3d1015e208474b86670e1a43aa1e8c32b288a09063b982411f1204948004241823e0902195cc17212a401c08d8f2885e31db451742a5820e07ec041821b8166182408ec57924d9041e02f8083000602cc304849b1236147434f952f0dd2156404fc6470c861cba02fc08300be000c05986090936246c2b5851c80bf020c02f809f020e02bc71486af0dba0a92083c1070656146a08ccb8f07fa34b2083c58b00be027c08386af001a21d4a218579008249b40d581fa820f1b74106409f8436027a02fc05f0c8220547dc8213020e046401e895d023a0bc48d08fe885e346742c98d048233190440a80291f72001c4df8119121e047610985b1041a1a7c20f411987fa2842083c689051a243c003c11d000e1f2408c405f810602bc02f40298052020c2f280af05e2017e083805f269a531a152c2a50657171c0cec5ff033a49ea178c3d105e24bf404180292a0a14b48e393310b8a19f410983c50b620cac0148fb90be221d4372869f0a2e10e42c7817107f21dc452b8bb329a22d821e9c3f922510f460418029015e066c36842f1810600a405783d105e2066c36f43d187a20b9c37443d18656020c35a8028865f0f4c1e88a54865700a4195832f005202bc2f2808309a2206ca67432f826a03441788df8865700a404185e5015e478c09a8fb9262e3f8a014c3f70bca020c7dc802906563f8a08cc1191e1100a61fc802921c62d32195d3310b8e184c24992fd24c6450c98b8731093616242f2844d01063ee4197832b15061a2454484491d460b9c2f3845d0ca50cae1fc8771169a295c58f8bb307a20cac7c1913e865f498c1fc844d03ea4e7c197877123262d345d289cd1736038c298901a8cf7088443a46138a36171c998852c8bcb37d40418fb90a5a4c5c0f5867b03b21794355840725fa498c1fc8771174a2ecc8228b9b1f06184a355c3f91bf519ee29693310b8e52b497e931703d6498c2d88df507f23ee4109851d2336146c34f85891bf6) (ReplayFast.packedGroup 6 0xfc462342ad85f63cd20edc2c705723f3a0e7c28503b5049e1c28373068d048e42683ae8207422415e9070808f191c0238232816717c429c85e10165013e0278468812f1a64a99404f83f2005c001952f03ee1cc4231804f086a10b404b8bd3055a01fc5528103094a048c09383ef031e47ba093d52f06ca2f4c03f8127031e291a093c3c3078226645278a3f279e1a2c5264123aa5e2f4c03f818f1f41040e00b952f1095025e231804f0e62073c00183130d32005c08186e6809f1cc40e780030ade07e400b80032a5e2f4c156807f0e62073c36e92fd00962a9423181f103ee1384091804f05723f347e88fd304fe049c6e782d3094a1a2c0c78096809f2f4c03f84e1002e012c3988fc91d0a3fac7f284a910961c3c3d5850b07c6013c7c68c9f1daa2b02091c2c705823e848919125223e0f5c09142ad855a0b1c16085090e72447a156c2ad06cb3f7c15c8fcc855b0d9439c82b91fcd073e00b81f9000654bc3ef8463039e07e400b80032a5e21e47ce85f90fbe0ab473584dc855b0ab400143658e723f52059c0b30b4a1fcc15542a58d320a921a3c3471d7d06560d8819528550d1e062800280370d1c001801a8697005ca97434796720fbc669419b98f6176436587d30a3242840cd421b843614a218fc5ab11c10b5e29582d684bf168c12f42dba94a2e9a16ac135072d087601b821c857f08443e7422b842608aa158cdd900e50a961588002843724e403942159c6201ca0e6c2150de209ea0e3c5e11601071630c8438835f149c7b2419b88aa10da0aacf8716f50416408892281a704140694131902e1ffc40b88051022201c23a8edf022a3b92069c6cf041903367568ed0812f271c4d384751349015e5f58a3913b203a450540238792004a00fc61d041e18ac2ac8e1a802f06bc00b92630436025c3b681af002e007c2f19263004628ec9258dac804706bc0118017003e498c02b8003171e28bc318859f03de464c0b983fd1a5a260462b83d724d2444a02bc1af0046005c00f8057145e273455290fb1662276a02bc1af003e178c92583ff171d008e0e28017003e178c93185c1129a055200bd42d25d2008c87d8c97038e005c16d8a8700ae0a941c781cd1b8a0fcc2958d5a80af0fe41f48b7516f21af4524401780ae071c0cd801705b5016e1f98d5a802f015c0118c9725d2034c089808f002e025402d81c70d3a38dc09885e308de03342ed84fb057e1864777864906ba0e0a15fc13100464ba40698113038e1a7402d80cd1c6e178c2ed834709f5033671b80cd0846073e18986e480af498c01190fb192e4ba4089809500b6071c71b813105963c1c53582bf00ad066e01190fb1d7e498c0118c9725d2044c29980d3012a38e416c819b0d02480202dc1c71c6e2e9c08980230d3a033406992e90262498c87d8c97063e0b6a02bc1c713020b5408980230d3a034c06683af1c6e4ba4931801f192e023c146805b0a661b840e780571c663b6218fc3af057e0754184831f048e09341a542bfa5c60d2c4c083b1057e4c04236434b8226041c0fe809508d90d1e97e848a81a7008c87d8c970e0e034a08cce931e69034e71b86b101a60462194c40d167d0b861f38b7a82634ba40e3813105b7466416ac01f0b4e0d1a0e7c5e30be228c40e785d309a6197c2c74131a4c6008c87d8c970226071c71b813101a64d9c0ec91990b4e1b9418d8315174e2604386850507623dcc15fcc7d0549034e069867a854b1d2403582779b8a2e0a098d263003e008c64b8131038e38dc0e981130bc617c434e92fd0bfe4ba43728de70dd20d1c2ba91af062a0ba426b41078226041c1fc912e83fb0eec1dc90e510762b620e6cb870a562e0a0e3c02321f61c1a0e2d3c9003e498c3f39104833336341fc8b9880474ba4011811309a2178c97e85ff0b7615e457240238046044c2f181bb0339008e0118113003e178c9318fe325fa17fc974819d171216442d98537283207140cc80e5038e2ee45b78b990e3605dc21481cc838f1db488a8a56838b2bfc5828afb147a15cc57a4199803e06640dacbad07f206ec6d04199a4c61db45d583f90376367a011c113003e178c93185ff25d216cc0da8023033207140e383ff1731071e5f58113021a071c1ff8baa838f14ac80983ff05722ee42898b4a838b2bac5718adf14aa29a455181b11109066608981b50bc617fc2d9801f03321db41ff8a56836b178c2ff85b3285a000c0fd4199a5d2007c1ff819906522bc45a089f51689066608982d5021a405c3b68739175a2ccc5cd401f803e1134931819907d20a7a0ccc779003d025e516800307e2288a00fc01f24c6025c0018b8d003e498c04b80031d61025e00f926307fe07f200fc01f07fe06640da926323324bf400f83e7043615ec2f192751f72000c71b819d012e0fcc9608ce71ab6355c40880e70a5627ec248880708e6371c2874199803e086c0cc800307e628620ddc3ff000506d68cc85b3003e06640018e8883330ffc00fd1990b66007c032ca4b00060fc4524401f803e019410d942d233216cc2bd92fd0bc649d47dc9263033a26fc86d8b83170e025c03585370a562dcc0cc81d929863ddc1ef845e8333131c2b98b6480cb000c6e983f115ed007e10d91990b2215ec2f192751f7207140b982db154a29ec4e2801f00ca11cc2a188111032043c3c281c7036a))))) (q (q (q (ReplayFast.packedGroup 6 0x48c2062c27d01890e2e9178c2e85fb0bf43e343859b461dc4574438382be0f74a33827a86ff354c39d437387220d3c1bf4367802e183a1b2c1cd04750d7691f87de86870c3c04c43419d7220a215ac30308220fe40a6864f1b56107439b400380063b2c1f2400386824a443a7800306860f3c1b48e6305690d0e1a0820f05690d06948874f15ba0d040018ecb0d8a0f221a0c4630e0d0ad69488add0d362e9c15a887885ef0bdc7bb9171095645da17bc2f71eea12b48b942f789520d02023c00307fe0fc402342c1a24a0b047f242a5854a0b1c1609080854b54d47d341f7a1320b1c7d9416d86ea05b20c5c18b0549066e17b8d1319c9058e2bf853d0cd1055635b850c818b3db46f58f3680e71dec5b94047808e2dfc0aa800f22bd011e0b1807326e21a245be8003116a1dbc0628b810d0a1bf46428481008d058e0398b7d02c62d8c00188b516221dbc0628b810e3e0e6c90e8a4916ea239c0cd8b7882ab1d9c039c01706862744643834325fa16c4001952f143a2ddc4de88b516ea0554298931707d627e40fb80728687013c5bf43079496053456b41b3860e06cc3f14307a2222be2180c17b23a50bee5d883f91b490ab629382ac85ef2a7455f842115b502c605891cc85b302ec3598d5108ea16fa169d3250a890b2620194a3081d0af687c836722c10aee1078213174d0ade1438478815702ac7f242ad81760e9c475814f10020e4a155c6e91fd21b9211dc2d9046f0df41a342099b4228bc2938d9883f31c8c19b41f1807a025404685af20a1032e01280cb068d07861ad876283b716e420f415b86fe0d1a08cc00d046502ce72985351b0d015e08c8a2f07f22732007c00f143e056c00b8a1f00ae000c643952f0e4a007c23481f708c61f7c15582370166210c0ed400f802e003a02bcc87002e000ca978dd31f7229ec086801f009e015c00b800f00060aec7ca41dba9224c6a039c0730a41063e16d869f0d2a2e9a039ca1b1ba24f9a00fc01f031e0ff41a3401f803e16c40398caf1d960e54082cc7d03e101ce4de83e907e2000c4df401f802e3ee4089940500e6076c22683f907d20fd4542801f259a2de45bd8b7516ee2cf439688070209076e0ed8dd303c207c61a383ed07fa2dca0f0c1db1ba63b2c3d141db8226005c38f85b103b6007c0018a7b001e4a8c353952f128a08541ca401f802e4c5c0fd839b0426007c34e41db9f72076c6b686b7068e501400b807307fa2e1c5c28b89077a2e0a0edcef50226005c001800f0d4e54bc3ef418fa80a01cc2d8818f07364b1c1078213172a2e9a0c7c2b1072901ce00b871f0bc20d0c97a8c6100e6104a0a2ca2d07f2272a066c42b0199046605c8771018f26fc05fc3f31a9502e600180bf07fe02e205fc0bf0006005c007952f13a24bf46d981bb1386332c7fc82c722a502fe001875507fe031a05cc9cb0ba2013c4e54047801e1b82020c1e11ab9006614091f6801f003c02084690032000c5e9864702321aa435f85590d2e02e463a81f9037602fc9ca8fa50dce1a2403f8047031d02fe0dd846900320104007811900061aa435f8bd30c8e156434b80b903f231d40018145041248f41f8871681732f4c001823b05764e540ed81f103ee27447d091e70bf2078415680b9017e2cc44eb42ad97a6479c15685f91f42035415b8b91138601ac270884b00fe0eda15bc0bd19950ab61638e8483b7076c1ff876f174a02f4063423b8006013c3bb81db946a2e8405e89c88317076c0c54209858e0b0488f4119803201045e986470136000a007c0030476003c04dc6950ab1003e007825d0232010400c800306ca026c373807f05120ab432a82090a1615944254209800613842268361071608243e587f107b2063c252884a855b0b247e1409b857a3f62007c23b000604642ac86910466003400586a900e20104234801906ca0ab416e800f1fb23f2477b827f2832096419083231f8628343e682d310cd003e00c80410232000c11d823300e21aa41568365001e002c35f809b00060c84216835d056e0b22169c1f923810ade270850b04da0f8c4c642ad80060d940058257056e0af415682c985723f12156c00306ca0ab413684e0857b0ae47f542ad80060bdc15642b79fb23f2477b8fc304da0bac156c3ff16150a960ed8fe08477191c08cc04100322f4a020c041000611a40fb86990ab2190c3228c650c8e049ca4882a480831a6411d8119008105f60be82c9058e43720becfdf05863eea08cc69920b208ea055c2c921c1010631d8647000615bc231843506160a4442c8c68804b049c0be814b21de0d1a00cc003003254bc09c84688033000ca978c75016e01046f0804308c2185c06e825d0156321c86986910d2a1474a2586e70d120a24156923d004a046400c83f116f104661ff8ba8804b000c0128e6109be0adc1e18e0f1d1e0ae487e912d06024042012c0030032009408c85fb0a4a456a08cc3f116ed0106001952f0ac2182c64386a90d7e01046ff82fb20b24e6c2ac81190d2a119415e82591bbe09b41ff84f8857b000c0b19419057a095c16942fb8006158435486bf008254bc64382fb28460ab2020c699060e09ec0208643024d0bee00186a92a5e182c17d8c8705590bee0018dff190e234c231843502322a2c12b886705a709b46ef42ad800605141f7855c8233046416182ac857b) (ReplayFast.packedGroup 6 0xd9c03b8139023a03ba04dc039002e15341a5813924da03742bc80ee80f7005c13b809b0ab6153497e897f192a06640f882f3012a011c5e980290dce1b1c06a92fd001e3ee400b807b082e065c86d894f1256027a179c5b31cba17fc0d085c7024e08eca5681cc83e3011c04d854d002e4bf464a897f04ee3ee42f8820f007a2c9c37386c7079214f40f885b329c639742ff81a1066e015433080912086260438e8727067a0d1c224840f05e50cde02385c7007a146c24d82f9012107c602381f105f32604082409f808e241a04dc09f002e026c373427784ee191c321872f0a9909de7dc83370dce1a5417c83f904ee3f8a17cc6e70d8e37d4a82820f04f64bf40338fb907ea16c40e282f8866f4bf400b8df52a0a019c7dc83f7026e083406a8bd30d2a00a42ac833707eb011c86d83f5034d0fde0238df52a0a4bf47dc9317034e2f4c01490db07eb0fbc3b68b8f15b605cc98243ef808e4432099c3ef026604e493683f724f50fbe97e8017192a0d2c2ad8b270dce1b1c1fa8e5d17c21a744718fdb07de09ec11d81f9069e51b21fad2fd002e3254a8843ed8b56523c09343d5857613dc06a43c3873a3fb21dec39d07510ece02387068757011c33843a7808e35f21abc66b0d1212cc08f4087810e0662138c271023d0c1e1bb83aa85f713140cc42ef808e2de41fc8d5a853f166c92942778ee2007c1f48b808463022c0cc41e788ea202440184e4832f011c0cb41ad800649d42e487be834f011c0d681979d622e320abc7890331031e42c811e80e7011c3c3405ba5fa011c7dc801700e6007c0018199018e016c00781fb034e065c02385b3001e005c00f815705f60ed416b8231074e2c846a34157808e003c00b81571951069e0238fb9002e007c0d3405b80e6007c0cc83e7008e005c02d8ca9008e541400f817102a62b640e08b3682e3148c3a8405b808e3ee402d40c7808e3ee400b8073003e000c0cc81712a0a49b41f3857b24f617243b187650d6e100c0f380c71b220fb456940c7808e06c4936857b24f617243b284030ec61b3435b85912a0a005c00f80c71b2e2b446798173257a4a1439a8514818f011c936857b24f617243b186b72a0a007c063951702a62b620f3c047183230447578c1282e3011c7dc801700e6007c001819902e2069e60c8c111e9a304c59b8c1482e3011c0078fb9002e01cc00f819902e2065e6cf8d911b3602ec298847509d63baa0b8c047001e01cc00b801f033205c46d281571b2d05c60cc849100e6003c0d8800305ae27d40cb823111560e9c0ab806702e2053c0d38eda832f011c0078fb9002e007c0cc83b31a8649fc395894282af02ec475847510023b7a039c0730331031e9368eaf0af649ec35b88f280e7011c00b8b8525fa2e247dc8b870a46124400f8b8d1c024ae4757400380e60fcc02380031f72005c1de801f03322e345c28b8702ae2d940cb85e111da180c0638a4b00d637943ce88071dca03845678328832f011c5c687191712248c273881102ea201c52588811dc9055e02383bd00063ee45c38017170a007c5c681990e664bf435b8eaf21b5000e023800307f209dc39883568007011c03a814d06ae011c03a814d1172055c3278003023e06641cd8307077e05d425180c710ae239c0cb4075808e1c82001c047020a011c390829f008e055c3838ecb07aa000c21f80751302167c390814d03320c1c177852f25d620b48d4877707861c7c41b8923171101d64c0808503ce3a8436b80748007011c390814d00050f560238721029a0f54001c04700060d5a1eac0470e42053438389811d9610fc1ab839b0d123cf471c835d1c762f4a197c04707aa0cba1f7c2970342049a1e1c047035a1f120abc04702ae0fd4390814d06ad0cbe32783c3060d0a7e3be8276832f011c1978b8680e7011c0cc8073032e352c39b801f053e0fbc5b98407008e2afc0358b73003e005c7dc8d591ab602ec89a9112880f011c0cc81eb002e3ee46ac8d5b107a02ec59b8d5c87df011c03983ef0e6d0ffe036811e832f011c03981990e6e0ffc0238df51ab617ac5b9801f053e07bc47695052a4a436c55f8d3902a605d438c83c3032d0ffe02383ef803e1de414f4073808e053403943bd8ef209de02381ad003e1dec390419984ee0fbc1de804704ee1de40cc43f5877610f458c43ef87de09dc1fc8b9a877b007c1de43ef8ee209da1f6c5ef03290fae2f78425032909de0238276877b1dec02383bd1b150e6e1cd83ba87cb20442a342d982a60b6208fc047023e3b141f48b1287b3011c38440cb9d16032a19bc40b066d0f46314862d0e850be64ae82f8878b011c22b435d8ab60d721e0c40b06ba0f72177c047170a053417743bd87f22e5a1ddc047020907ce23081f28773455c1638ffa865f0fe40a68d9c830b060410882bf0309069e2d981a683d3101c0f441bb828a2e341eb8a4a828b0fe4197411f987e0fe458840b9873208ea029c11f00a5015e3a78c1e809f392c37786ed0881003e0278057001e051405c89cc828b013c0dd805780ae007c0a2404f8ef2013c06343b78d9a1b921d9cd911452365c6088d8513ea2b42047c039011e1a2c96b4339893e0ce21c4c38905950ec631e81cc874700f415b82870c2a08ca161c017012d02ae05582c3058e3ef20b1c58102c50e5e4ee8232872743bc0ad427d8092)) (q (ReplayFast.packedGroup 6 0x1f7a014c093008602542f0805f2a0a012c54487df027a00a405786d113020d1c3868bed08724192025c04b0086017c3ef86e90dca0aac320822b0d8216c40e283ba812702542e3809b0a36126c049409b80aa024e01e804b00be4c0404995050121012e02180950b8e017c99f809b2759010e00b80950bc2012c2e38043267e415476a4043812a171c00b804306e2505407e80f701ad0dc600b804307a20dc430b8135262e017c23782aa86e30f4400b8de1012a171c28e851b0b1615e43608df5295a171402f8fb90be21ba40cb81e90e520eec107864106e209ea1e8c0171bc2010ca9780d7014a0f421b8c1c513020dc21e8c0950b8e146c2c4858b0af2147436094ad0b8a083c02f86e90c8209ec23f8689038a0f4223fc6410be20dc4237c9810775025604a805f0dd1011e0238c5880af011c02b41e9808e07a20ddc04703750ad602382b486ff011c1bf404f808e013a236c047129d0d0602383408367011c0d94301808e0c02164c047059102fe02380be8413011c10440b3808e02ca083c047020d0ca6023832888d3011c80641fd808e07f2233c0471051080e023820288cb011c3064463808e1cfa07ac04701e9117e023897483c7011c0f14457808e280222ac04712f511360238ca88897011c7444449808e464a181c0470605111e02390d4888b011c80a4443808e1e0a202c0470809104602384108883011c53343c7808e0f1a21ec0471d950e1602383848873011c385440f808e103a21ac047124110c602394b48187011c0614201808e0802216c047117107fe02381fe840b011c10241fb808e07ea215c0471a9910a60238d988843011c6c8441d808e350a209c047170d10360238d9a880f011c6d043f7808e33d21d6c04715a50dee0238c1286cf011c6a2434b808e369a19ec0471a8d0cde0238ad085f3011c55b42f3808e2b6a174c04716e50b660238d148527011c69c4277808e3562112c047157d083602389508417011c5c541f1808e2d920efc0471709075e02389be833b011c5c7419b808e34420cbc047088d062e023844282db011c673416b808e33ca099c047185104760238a9c820b011c59f4101808e2be207dc047180103be0238a6081d7011c22440db808e1112069c0471ac50256998801724ea025406984d901b6003c075828d15de001a075c6410d1e3fa432d851e81b7011c04a80d30bb2174c00b92750c824cc42f88ec30d1e0a3438a813d0c360be2069d32f0a35025602f807724f6025409a809b90361f7a04ac0770bfe16cc93d801700be011c0fd80fb10362bbc3ef40778dca017e02f809501dd017e02380770dba083406980f70106026c02f81d9002e03ac5e982d501de171c06d851881df011c03b86dd041a026c06980f700be07640ce40eb808e01dc36e820d01a603dc04d805f03b2067402380770dba0834069805f062e026c0ec92fd1f72171c28c858b0b1203ac0b689ec81d7011c03b86dd0b8e146404d820d00be076406980f701b74e440fd40d3808e017c03b86dd013608340ec8fb9088d017e023810500ee034c344805f0dba083497e863b002e33e42c38097044a185c06d40d3808e017c06980770dba171c28c8589295a026c2fe95270c761a3c3a3844b0e0e156a02fc0d30b8e52b403b86dd2a4e18ec02f868f077601dc00b86dd041a026c16a85c70a3216242fe80eb04162f4a075c0770dba083404191c680bf01dc00b86dd041a026c16a8fb900be37d4a8280f717da471c0238bd303d2062c4c0405f808e005c03b86dd041a026c16a80eb29c6017c06d810481d7011c03b80170dba083404d82d501a617f497e81fb02d63b3c8e380db808e2f4c3838980812b01dc36e85c70a32126c04d9527041a4bf409b809501b606849a540db851a036c093409580ee1b74106801720aa026c09b85c70a32126ca938091012a00f4a71805f17a5036e344828d239608ea069c0770dba026ca93820d0c7617fc2bc85b3269a034c02a8137012a4d2c33b828d06ca049a069c0470bfe15e406d80d323a2067206dc04700ee1b742ff85790a3217649a685b30afa15ec2ba93310136549c106863b1f7217c47bf80db1bea04d40f48bd3031604144c082e9023e16741d681fd221e44f41348f6681b701dc2ff86dd0b664cc4a9392fd1f72011c0078199002e036c7f1894e81b7011c1f38ca9013e3a2204dd26d24f615e44944077964e01dc37380db0b8e026c03d94af052e026204dc04701b6172403b8b2701ba026c37386c70d2a005c97e8fb90c8e434c13d8559088e110c0828df526a626d41bd800f0202001a06dc047164e026c7dc844701d649ec04d8077002e37d40ec800f01b6001a075c07725fa1b9c2ff8579164e16cc04d86c71f7201ec07580471f72005c5e98447088637d46b280b881bb0844107807a8137011c04d86e70d8e3b2c38383c88137011c00b80771c4e4bf4771819905ee1b9c5938fb9013607a402385cb0a7a4bf40cc8fb9002e17c4a718df5001e03bc330811d03be17f42c7872714ce066c06e8ca8823b15f40eb926c81df172c2e38c9c8137005c03b8e2725fa3b8c0cc82f7164e17fc2d9809b008e37d40078fb9002e299c6548e8901bb119c04fc53105b1026e023801700ee389c97e8ee303320bdc5938fb903d101ee5fe8293023d01de03d809b0266083c16884610696) (ReplayFast.packedGroup 6 0x3a0e1c83d0005070697e800283730b0416382b91fa506ae0148002833f3d4425384ad1e9d064689c913709523d4a0bac4c5033205d40c884191eb5064625384ad1eb105d62628175033105460e8815082eb45547ae84a922a1055e00b800282a3074c0ea8308829b02ec1698ede823310040cc410f83ea003a083c00f03ea000a07fc2a90871038e33b868106ca009206bc727007a00741a9843281671e8461a936b0321023e1b1829b038501d616481e88007000c03a40738b6e0662036c4911a0d000e06b806d00e61c7c90e83bb10720ac4001839523120eec3a083690996015a039c06d087a0e6a036c07500e601b40cc80b3242a483434a845a80db01b424f808f0a5e14d41d3800f076617ca047c08f070a038c22b834707fa110a071c0e30682053422140e3811e0e141e380ff078a532441a879b1056043c03985b9093e01b41d580e30886482c1bf92b302fe19cc9588789029e07041d381a90356067c09c806708d616b448a8ff081c701b41d5800f08ca038ca0340ff80e64e7c2c692b1029e4e943e18443029a0802047c59b00da0eac039808f078a110c75c814d25d6119c416823923520dfc4ce85ab0a8e0f1a047ceb900e64e241bf806f25d620bc047834719020f1c3d08443029a064c0b98466811f1e8403783cb03220544221406d80e601b43a283d900da01d4059807307761c0c37e815f0c9a0e9c04783dd0e0a0f1c90e815681671dec22a408f8c4e156c1d2408393ca15345d3406d81060e9c0398689078a1a1c0cc866b0776110c75c843d00ea14bc2cd829f105e1fdc047846900da003c8e88e43091e126c2e384d9095e0fec222406d80ea01cc3438199088605341a0829f105e1fdc75c81b30b3614bc34483c50cd601b41ab84b52952111464082b4811f06642cd852f09221ff4257806f088a115c225408380e61a241e28687033219ac1ec8e371356020c3ef80d1001e3ae403680b300ea2104234859b2425020e1ec8e3713560aec0398689078a1a1c0cc86730cfa0eec154808303b609ec2cf838506e6003c1bf8eb900ea02cc9c44083841e01cc1dd808f01061a2433982cd071203fc37e83b3002503fe047808300e61a241c482cd077603fc26e89b481ff023c04180730d120e241e2868703320b34339866b041e0eec11982a900260f740ed838500de03fc0a783750df21fbc2e485d9078e09f428183a71bde14bc03a40ff80e6023c04186890d0e083c1dd82330552076c33982cd0712004c1ee831f01fe023c04180730d120f1410783bb04660aa40ed83850ce60b341c4801307ba0a9c0838381069e0dfc18183bf22cd041e06d830b078503fe1c282a700e61a241e2868707760ebc266837f070205d41df835101fe041c35186e4820f0f1c1c281e503c61a94221844718ed023e03983bb13ca08b4113864b072d020e10780730776023c04181070dc21b242b541078546046417340838c4e020a047c3bb26e24bc437e838301071a641d2404380862f4c00b8cc5011e2e9c97e808323063ad411d91d9024d020e5e98ba700864bf417f8017130e00a42f8808f034e041c12c84390b66538c04185ff1d3a073c2e285c903721b741928323040a19bc3b1838f9fc611b4127c3f30eda034a102d4970742087c06d408381063972083c6ad2199023e1dd8bd30086096421c8ba7076638dc2a6898703b60fbc03a8205011e041c9508416820f047c96b824e811f003c04786890d0e06640838535071d0fbe5e9843900860eec5d383b30a9a09641f6c5b1083d0966341869c8373114c0dc404388722f4c5d3825907da18ec36e80431d8e3bfc02b843d04f619747be83230b9204d493d846e80872e9c5e9825907da1b740d380b71fc601cca828605002e4bf41f790db008606643459321023e04d4192840308da333c2254043834e165c7f1804287db069c05b86e70d9a3f8c03995050c0a005c97e82ff21b6165c1f6804303310fb69bd932084b310e45e98ba7077609640cc8ded0d0e38f490685b50d9a0fb41c8852887db037409c931707d9096623f843d04b10fb675c845508bd09665d386dd0ce61a2431d83bb018610e41c8907707ba076c13d853d06e6120412c83ed1de11206191832101e6036a23fcbd3093e0eec21c86e70d92073c01c80c70422105c8678e6488df069c3bb807488732e9c313861f0c560a5e1d983c8839f0a5c08f80c5818a073c584877f1e750a465ee8af4818f0a440634435898a066478984ad094e3c4217bc2f705f50c1e185848284a3083c3a2856b04a20c1a20cd14f095645521ffc29307f22d8a1fbcb4507f20fda161c2c305cd04567ab8fe1022a40621e8c13f0482003a1bdc8791d1a2f4a09dc13b06f506960d2830d06f717a400741f383e639a21b8c7b502d50cde33681a685b7054c36a407d80fa066205fc4930331003e00780be85b3166408f41d7803e069a05fc761017e075a155c5af033108d693a819884570c545e9419b9916066c20c82d881fb0dec1fc8afe81af1ddc0d3409b807a1aec6648615018608d204aca4f07f20cda041d2fd034233e4386812680ef15343698623151a21e202fc5f10a75010e3b6819d05e610d4224815308ea43b2014c043010601dc02f80290d820b6a049c76d034d012e00783ff0331010e014805f174d00a6014800f0126010c02f80071b76))) (q (q (ReplayFast.packedGroup 6 0x4bf401482ef002e03ac0738527099e025406680ad00821dc4174809f029a0aac23983e5100e03a40de809281d31b9c0aa81d081cf00a4177801701d6133c04a80cd0bda02b43b882e925fa010429b815302e20aac93681ef01ce06cc0b983fd1c0a4ea4231879f1022064c960806701da069a04ad2fd0129016e1ad805a812b025407481ef015a007c17081a7002e00a40d680eb05de49b41ff86d9055503a6074801f05c2069c07380ef0ef20ba2077c0ad00964a1493582db02da0f5c1ff806707660b62074c0ad031a007c17081a71406118a04ac01f034e02b4077804b02da03a404a82e1258220643c2937d02de0ffc48e811e812b169c2f0809501de012c0b680e9087e020431f918d285d03a6077801f015a06340738143107a02b43d682e0815b03a400180ad019a05b402580ef84060ba2074c0e9000600a417780ad019a007c0d3809501de3b1c366888d07fe015c07382d7076e1b9c0d88296815b000c00b80eb015a03a400180ef0a4e03c2056c0eb015a1d540b080db06063b5c001802905de1dc407d416181d2053ea71800281e300a417740ad81d2000c3b882e9009605b400b802901d60bbc07880410a6e02b407dc0e901de039c0d981ae81e303a400182e9009605b404a80ef055a03ec0f5816081db03b4001404196f60fe402040ed803e0334076877105d103b604a820507f20104025816d066a03b40a783b3003e03bc074883d027a07bc05b80c901ce0c140ae8403060609340c4928e81db03b4078815c840b081417480ef01d2054c29b8003003e03342f6801700524c5c07582ef03de133c0b881b3104606f44088b9f05f50816102800281df03bc00140b5854e02d20b6cb3d07f205b2102c01f0ee2033207ec0fd03a102fe05f851e82370ebc013811b0b85080e00f8779034d044e089952c8123044c048408d8226023206cc11301b1042608981088217044c0854201822624ca0fdc1130401050e08981fa821b044c086400f8286003a09fc13f001d05060a0800e81130224007407980f2003a043c087001d0346068800e826b04d400740f781ee003a079c0f3001d07be0f7800e81e303c400740c98192003a067c0cf001d04e609c800e81db03b40074137826e003a098c5950261026e143809a83eb18bc1b941f383e60a920f4c66b0869025e04b82e683cb1de42144091893e02420f1c49f0909075624f848a83a7127c2434199899206620e8c4c10331072e2618198838f11f40cc41c5896e06620dfc68b033106f63438198811302240cc41b18cea06620cac679033105ee25c819882cf12fc0cc412d8976066203cc079033104ae2d481988237125c0cc40fd892a066207ac5b5033103ae13b83f916ed03a611283f91491039e87880fa81a710a41fc8ba4819b034c1fc8b80812b08341fc88b48117189c0e240138576004a02dc211060d012e07e80030096016c0d383f9049d016e04581ad07f2016c04a84cf01160b741fc80e724ea03340d985c901ea3b040e586b70ad1039e07480cd87f20fcc07d404b8096022c391801f0b6202541fc950513e64cc497e922103321d2c3358813038e0d2c76d80e90199012e04a808b001e039c05d8a83023e0cb4910800f0a4e012c0cc812d25523b9204ac0170899022e16e83f9012a03f428385eb0006005ca82800f01ce03ac02d801f25a6069ca71810d0236107410183b502ee37a438c81b110ee14dc2cb87b3023e20740458ecc8237133c05d85271c5613a458086350b2e06fc9df40eb812a03f40019505001e005c1fc80eb083a10ac08d81d081d7025400180eb03d605ec07e9505001e005c1fc812b0852155c4fb8861023e203420091ad033104ae0018017012a16cc07581eb05ba03f4283950508622cbc0bd800f017620f4095811b82362022095c52701ce17c43968edd0332123c3038e0d0b1e2c947fe411b8a4e02ec26793f882330744939855681d70b7404a80fd0a0e000ca82800f002e043408c82dd012a03f428380032a0a0434075800f002e0fe408d8425025610a435c81668257039c570411b812a03f40019505001e06c4073801707f2107421584cf0d7215a4a7f411985ba03ac07382910406128457040fd800600a41f982ee810b021400740efaa0a003a04ac3f90006046c014809501de101c1b3842703a6066407e92fd081903f600185ed07f200a400b8421013e065400780fd13e6024a077c0950006046c00b83f901de1074214871b084e1ae43ad886110c620343db886b04061db408c81a681df0254001811b0052005c1fc84cf01de10ac0de81990b5e4bf41a583eb0892535400782090176039c095814d07ca047c23988070d1613042478edc837b0fe429192fd0ff60d2a077c00307f21ae407781d3033206f497e833c83a7000c3b689d1034d03be0018095002e0b7449a85570332217c43085af0fd6203497e884703a2024c08f800f0d0e296a04ac003023600a400b83f905f20bcc04a83ad126a06641fc8029075a1ae400b809502ce155c077886129aa203400781d18a4e397a08dc3f902360fcc112411b8006007c0d383f900b64b4c1f392c110321e1408d83f3052504ae09587950f2e201c3d0850f0ac64dca08cc9f3001e274408c411b87f2069c9be90da822b04540e8811b02423e3a0e8cefd022e3c3a088d3110221001e003813d827a) (ReplayFast.packedGroup 6 0x206c039803900120ecc0098faf218202348388879006200ec85d863900aa4c5422c90ac80ab01cc01c80af00aa01fa046c2e7051a1b8a03fc1ab021501d60b5804b03bd01ce1d982cf217d01661b690ac807700e48388faf07660024322803f1c6e52842449479217900e65f7800e80330b0c0014013823e00260048019002609a413f907a8027002400c803920f1002600c805904ba004c0f9800900762e9c5e986dd1c6e000c41e926d1cba49ec98b857b0afa41542e485cb034e1de43b181dd07e900ee12e8009007a00ec23083d100aa000c9368e5d0f52059a01dc0090c8209746f3800324da4c5c86c816680270064009803b00b33c7c78d82671e4500ee009825d001200641318389007641e47d18121001d00ee134803984da4242009c019002600e483d801300724a7c8374039803200e483c827320cd00e6133826120d5004e00c80390026392472782671cad00e612e80090f2619040b3809f21b2195c372401384ba00241c4803d12ba004c01d803905e20f4201dc25d0f5201541e8401380122574061825d071201fc01e8793042600641e882f1007200ec0a3865900b2069c85881fd037605141eb80d70096004c08e403b8012257401e825d07120f441788039015e1e4c1098073030606f401d40738012257401c83d100aa05ec061825d00fe190400c86590b1e016401d80d7069a1054009811080b306f4004403b83fa42c201cc15902f206a201ad3170005008682787a88033002401080190cba0974235802d007200d42af8399015a0f44230908c806b00d403a403992ba01fc32e846b00b200f4016821107121e4c15782a7077a004a01ac95d00fe1974235802d04220d3c1a683990451006602080190012197412e802b13d2157c710827f1e3a0f8479240198042097400c80350276118484c40358012197412e89e9234e00d402040198042002432e825d005a0164235807f12ba010401a83890f260abc0099093069e006201ad081260e0f841cc90928043002432e821104ba00d47288e4f20d6424413c8f1f005a016401081f3174e2f4c21c863b007209ec1e6803b00e603240488167012501ce0138353260e010201dc03902fe0e7404680c8806b002432e8021174e18ec108825d006a00ac235843904f600b401d80ad07620d3c6198346807742141399068806b00240108ba70c76097432e82110abe469c03a8439073e0ec413d8c3307520d1a010c00904ba27a41e8803500420c3c16786e4806b097400489e90cba11ac015c32b0281008600481c90c761a642ac942d0005006602083df0041002612e829d00e600d484b9091050a3c7c01e801900b203a423086471ce23e9c038835f05ce420404e8009014600ac16e909b0d260a843ea878f005e40cc1ba803a8013420404e803d070e42741bb8e91211e4c1c81980090f1600ba01ac073053a09740668461006a1164140827f1f623cac163801900b20b9c845809d0136026486382e50dd6028204dc25d019a0a7401a828104fe3cac01e8e7106be11847d882c705ce422c0398019013640f41ba80ac81370274163802f0f021e2c85c834906320284863403584ba0a74066846100e642bc7d5812f058e006417390851466026c01a845d067500d6842809d04ba28cc16387db0fba0d243088477005e00d46169036813711847d582c705ce421404e8a3300b242bc04c90b3014219441a487db0ee20cea039c07320fe42bc135907a80e7425c424909080330a7412e8059007a0234048807301d6006407380cd06660cb41688711048203b404d810502d602ec6fb40ed807a03ac03980ed062e01d41bb8a3681db156c10780ef034e0ddc748839b00ea0c0491c40e7853a00f412e8059011a02440398019210203b4073909281df191c10d81a681db097401e8059011a02440398e4f0136420484b80eb062e0c64800909b05fa425200cc25d053a03ac17380cd212e393c00c830b013503ae038864701d5026e051817f0135006601e8059212600640bf81790146094c238401983520104616801881d700f402c82bb00e20e8c0fb81f3045e09d40548e2d004d03a6066909721220a1478f825d04de41e402c86e101320c6418790932102039e1f08040819b42c414090c4815b010401ac075062e0f8c01a403b8076010498380cd165a09fc05640cd808200b48f98041050202b61f19084807701d40209307210600ec01a40759166010201ad09f023e423c801827320da00d423090a6807721742af83172152197417290a5213e116414081328043008418689ff298d0086801908f004200d67d48117027d008624690a68033006408f83df0076423a00cc40307660f7c12e802120da18dc03a909f211e00d41b682190f7a1f74056900305da0062056c6b5007206144604075a5ee008620188b307660a1c11082cb006a04ec02e8a730042206c0c08074806b0f7c8478035048a047c01dc281213d00d61ef908f080622cc187830d006a047c1418f2108f219940564035876600d414382cb034900d6847866b0766100c0e7906d0c6e00d43de87dd08a2084402c909f06da03341be803b01ce103c0c081230939039e16e898e819b066c4c7403584ba460410c803506be0db44c840ad87e60fa40f8841108361daca8a8100813f16c40014095832a03f2020c0410005024e0bd858e8083)) (q (ReplayFast.packedGroup 6 0x38a013c081006200bc08f828f004e00aca5086e6805714e401f85f71c8200bc07f802b07aa347415383af0c9a012432c8d0d04f610bc37686f50725009e01f85f71c8200bc07f805d295607549148213054e1b8c0b1812d038a01f427984ed075e009c0db8032810300c4720802f03820174188811f010200fca5581d524521b8c118808909ee050c1e84081805e0a3a028c02f10f22f4c026c2cf06220132024c5490a96049a018c02f00a200c4024811f005e03fc12282491c82084406d835903c10146022803f17a60c340264031809202841088e41005e03fc08f8249048e09ec29e80b50102027415382cf004e01440a38149011e13bc27a85770be216142c180311cb5023e013814b2452023c0ae8346813b01740158325014a12f409a81c2810300bc07f8211049209ec29e824710f22f4c1538051107e090c1dd80c306f20e2a028c127039a0d8c11b404d893204f2024c0a10422390401780ff023e092413d8049062e0c2c02e8bd30056013406480810dde0142040c31706162f4c0228e410056122405f805d0422092413d853d0bee020404e40518422092413d86f70725013602284890256084425e805100050126720802f01fe0844124827b019a0124378804d008a00fc068404d848e08440178027018a4c4419c804c8093033401780a7009200fc1218126809300bc05380cd048e012402680c5008a03465e9830d022a04f2062c21108f6054406240cd81f20a9c19240c58422108c079830d097a2f4a026c211005e00ac0e382a7061a0132024ce41005e049c024824309120a9c01540b5805e1bdc37780a7857a056a050c2111c8200bc07f8403023e091412480d706b61e6204ec045097a029c26d40818a9e1544093405b8426016a02ecba705fe2f4a021c48903a619242f085a7107a3e1492781a1040100ee1c781a68067163c2ef875d007500c62fb85cd03f60344280402f8006055c7ce40178126149c057400987d20102003c1ff00110016165881b000d00067b5802f01e23dc47aa8001024a0d5477d8f23014a3dbc31d800308ba005c01482d5042a00c40198f4105d6010c0ec810d02120c440058f4b01b20012021cf7100023d9c21b87590852149c2034033814a000402e8de302163d9c0408759011900c60008f55024a3bec1aa8f23005e3dbc001801705aa097419884610ab6049c11d80b5121100be7b781cf00023d547b581251df60d5405282d110a60ae4019801981de0bea000c02f1e96006400082e71edd000604e8efb003221e471b8043006208ec1c980a105361f047b4878f0002138c7b54031805e3d2c04e88790d323bec79b80311eaa006406f8f6708a203ec3e087bd0f1e1f74066833f1e1a09744f480c481f7027477d82c51eda3dcc05ac65d0761028679b82b30726087414d8f68813b00bc7a58019059e3dba021c28f1212047a00cc02f1e960d1400c8f6e806712347b7402f805e0ae47aa402f9ee60a6401980f1039e192c01782950cc602743ef8695039a010a04ec03301e2073c1688f6e805f3dbc32180330d2a03c47aa82d11d223bec78a809d005e1e2c1a4827110ba198c78681cd01f64aea021cf6307c60102019cf7105323d540218efb0fbe027471b80a10faa1e3c05a802f00663c547b4829b1ee5010e7b8804305a21b92021c2991eaa0b94001845d008601ca07dc3e31ec503c636e8f6e81df067c0c840a984ca062c0cb81870bba173c2ea85c90d42531c094800303ba005400680a90c0607bc0778113046903be00381ce80771bcc3a94037807600da076c03b037503ae01d846c81d300ec19440e78076101206bc03b0821033e01d8440819b00ec3f240c1807608f205dc03b085902d601d80c0800300ec00040af8076104a056c03b1485028e01d820a813700ec0f840938076077a048c03b1711019601d8064811b00ec0ce408b80762d1a03fc03b15e101ce01d810480e300ec08040598556169c0ea405593ca436413d85b1011501460f7813f1bae032406783ae809b0ebc8c5830900fa046a025c6150c32008a01dc3f3008100e629f85d30bae02d401340358c8e01c200dc3bb0b6206f437486e70d2a1b241c887431c4a006c1ee4013806a004c0d3800324f6005c014926d0b9215ec15587790eda00dc02580390ec61b341b8852307ed00e60f28523080d00de0ef85230825006e32281d08027004c838801b217600ec0818009040e1ef43ee8bd3016e2e9c71b90950c7200dc001845d23fe20f498b926d262a436c02582ab17c6077a015cba709ee2f4a00dc03b00262e9c5e981c305fd004e84a83b300a201340098221130200ec84490ad00560a2400d907c805742b401c802b00260a5415f834706de0d8498e903a80a3013484a83b30026260401d9089050e41f4856801b85be006c1b78361218640ec8fc90a2809b0ecc00980090076422416e804d217e0b447d783d10072027418e831b051a42dc83e90bd215a0f841c6823e809b42541d980131302430402682d10dc60d1c1468289215a1e3483e845900a1013684a83b3002600ec8448faf0072027414680a1217a42b41a484590fb6263a01dc073007601341e8803900260ecc18a808c809b00ec039836b20e23ebc004909507a20dec115830d216e0154860907d0f76195490c804d215901560188059042d00ee03983d1212a) (q (ReplayFast.packedGroup 6 0xc00382ab24da001400f800925fa02440d38093005202bc0008073001601940a181ad013629041a3804101ce14441f8806700d2047c0df86670dce0664031930a8017055c0008009000600a400392fd012214dc155926d015e024c2678017029e03040d9881e800f055c0018029001202bc0498001001603a40398ee5000e203c03287b9029e01c491380408017055c0018005003e069c2d08009012600a4057800100823b1c04d871900160194446807101ca05dc20d806c8017000c002801f034e00a400480af000227d4003807101c22b3a002c1570012024c0018029015e000400580e101ca01c44b08065001a01ac2d1803b0776001404884750262150a006c0010012000c014800b01d202ec00d803a8017055c004808d0176024c0018029015e00040058065001a00ec0de801b256601cc08c809a801b055c004800b00ca000c01480af0126133c00080171dca079c048803b21e60eea005c1570012023405d8093000600a40578001000e00ec0de801b00e604640fc809a800f055c0018029001202bc04984cf0176000400b84911dca01ac2d1880b101e079c3fb879b01224aac25885a70bc219ac2398c652a4602cc05b80bd0e72069c38083c10e9500160ab800300021c1419a8c6526e20594021815711f10006009804107660014001810f03de4bf400c8001001e00a4008843d0029000600c800303de002c00280070776000400680ff0c4200ec34481f5023e035c06d824a8033000c0f78005041e00641dd8001001a2604310862700aa06f401d4015802a055c03a877907a641dc0d3401982ae000c97e802903de043c008801900ea1de40eb83d2803300a400ac3e900ca01c40d980af0122257c71f401182ae0dc403983f7011602b403f84cf0a6e1024111400b800a002c00183bb000214f406181ef001a00ec344871d0b621bf44379224801b3b1c02b400b800a00340018157000a1974008825700c2018c005825508d6043c97e8e07004e005439185b100bd005632e801521b21b94320818e802b197412b948f04aa1b74168803b01721da2008c211000a1a24008855b043e00ea008c00505121b94007c6dd031d003632e800d23be11ac09e400d85120a2c0114005800a003c09c800701aa2f4c43c8e950a9a0054373801108a6096c1a183c9010a14f400683cf035600aa008c005018d003600e800d0152037c02380b901620e4c2a98168801f073c002c005002200bc37482e705a2006409e83e105ee003c94e8196800b00bc00882fb041e001437486e70c32188431383bb05a20f3c1f48981027a157c0104011805a022408f8079010e00f400381370272083c374835d0dce01dc1738e71013200441f48073004a0d6c59580ed05ea44b4454911f2022014c87e40258c420092016c6e7000e04e4107835d077600444c086210d760fa4010802583561b6a010c157023e188410786cb006e15ac19b8c5a800b0fa406e800100e600841e486e3031e00bc002817500321f7c171813503d240ba010c0211bcd008e35a813c8043000401080cf004600bc16882f7001e065a011c45300f5008630a80dd22f90046008800102721f7c5e983c907d2324401789810ab600843c880ea804300840468073023e00f42bd857d03461ea4032825f0136094401d4021804a03aa008c00103da1b9c34f827b0cc6031c1738de68003001c1dd83b300020374008815f01062794187807a8023004400380010dc2055c1d9855b027a434c0e7401182ae001c00080dd07660eec07080f701e604d401186c900220bec1f4809300e206cc05785ef099e15b477240018776001c1d98021026a035401186c90ce619dc0d88003021e047c0d3803b000201bc018402180420aec36e8c828043008401686cd007500b600383b3005a19741938323009a1b92016c3b307921b92010c007076619cc33e8689023e0084108820f042616f464140218792382a003c139000e008406a83bb005a19cc0de867d0d1200cc37280390ab61a6401a8bd28073055c1dd81db072209ec50781f50f52025c22740338ce6035436186dd072200cc3ef402d87761b9c3a286c30d920e42010c13901aa001c09b83bb005a00e43ef86330816008436e809f0e9500e60018007027203541dd802d00960aa41f6402d82ae04e406a8007008a00fc001801b005200dc3b880d30a4606d2010c01101aa102c5e98323089e00f473882b707b600e4a5880c3004a410c010400780761b3409b8139034e001c0428e1d005a07bc97e83b700ae1b9c027828d019500b670e86cd01aa07fc21f8c45065e0144143817c800f041c0ab811f0d9a04dc0338ec7000e07bc21f945b0012024c032809b015e012405140079d8e1b3400392fd076e015c373804f005a032c1618eba80a31b3419283270552092402d86190c01012629291ea808b1b343ab403f82ae06e40558097077100ce18783131a0500c63bc806480571c4c8e287de8003007c21d81fd0001003e09e81d9001d009e15581ca804b03d404a40118dce000c720802f004a004400d9263184a078a008c0110075009610992fd00b90046012825d1c82007c01386250022035486c802b0469009e720802f01fe009c02c94b903c100ae27a85e12451009e022803f00a20f3a012c0270062047c373802f01fe0c84193828f007e52ac17880250aaa) (ReplayFast.packedGroup 1 0xab8001000600a40048017015e024c2678005000e08d497e85c9012214dc00592b50366207c038400b82ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32450 : (runProg 6 (evenMask 217) (s32450,get4 s32450 0) p32450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h88 h92 h93 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u64 (R u62 (R u30 Z3162 30) 62) 64)
  have u58 := (R u64 (R u62 (R u30 Z3171 30) 62) 64)
  have u54 := (R u64 (R u62 (R u30 Z3173 30) 62) 64)
  have u46 := (R u64 (R u62 (R u30 Z3174 30) 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32450 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R (R Z7056 u16 16) u88 88),(R u1 Z4 1)⟩,⟨(R Z827 u78 78),Z4810,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u30 Z1540 30),(R Z5258 u93 93),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R Z2483 u104 104),(R Z6056 u88 88),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z179,Z4032,(R (R Z7320 u16 16) u88 88),Z179⟩,⟨Z1007,Z4952,Z1007,Z1007⟩,⟨Z1772,Z5425,Z1772,Z1772⟩,⟨(R u120 Z2667 120),(R Z6364 u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z344,Z4320,(R Z7504 u88 88),Z344⟩,⟨Z1167,(R Z5067 u78 78),Z1167,Z1167⟩,⟨(R Z1993 u104 104),Z5560,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2986,(R Z6725 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u107 Z551 107),Z4600,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5147 u78 78) u93 93),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2233 107),(R Z5746 u93 93),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3320,(R Z6871 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3724,(R Z7129 u92 92),(R u65 Z30 65)⟩,⟨Z921,(R Z4854 u93 93),Z921,Z921⟩,⟨Z1587,Z5300,Z1587,Z1587⟩,⟨(R u113 Z2512 113),(R Z6124 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4124 u78 78),(R Z7345 u16 16),(R u1 Z211 1)⟩,⟨Z1065,Z4971,Z1065,Z1065⟩,⟨Z1840,Z5451,Z1840,Z1840⟩,⟨(R u113 Z2725 113),(R Z6444 u58 58),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z365,(R Z4380 u93 93),(R Z7570 u88 88),Z365⟩,⟨(R Z1196 u88 88),(R Z5088 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2048,(R Z5605 u93 93),Z2048,Z2048⟩,⟨(R u107 Z3033 107),(R Z6768 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z602,(R Z4740 u93 93),Z602,Z602⟩,⟨Z1403,(R Z5167 u78 78),Z1403,Z1403⟩,⟨(R u43 Z2250 43),Z5773,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3434,(R Z6917 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,Z7191,(R u65 Z66 65)⟩,⟨Z959,(R Z4906 u78 78),Z959,Z959⟩,⟨(R Z1619 u93 93),(R Z5364 u93 93),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u113 Z2552 113),Z6208,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z268,(R Z4164 u78 78),(R (R Z7385 u16 16) u104 104),Z268⟩,⟨(R u30 Z1103 30),(R Z5003 u93 93),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R Z1884 u104 104),Z5485,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u120 Z2816 120),Z6516,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4476,(R (R (R Z7646 u88 88) u92 92) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1254,(R Z5106 u78 78),Z1254,Z1254⟩,⟨Z2155,(R Z5662 u93 93),Z2155,Z2155⟩,⟨Z3092,(R Z6796 u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u30 Z688 30),(R Z4759 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1422,Z5200,Z1422,Z1422⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z5827,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3495,(R Z6944 u58 58),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R Z7272 u104 104),(R u65 Z128 65)⟩,⟨Z991,Z4927,Z991,Z991⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z5390,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2613 113),(R (R Z6280 u16 16) u54 54),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z4220,(R (R Z7428 u88 88) u104 104),Z300⟩,⟨Z1150,Z5030,Z1150,Z1150⟩,⟨Z1950,Z5526,Z1950,Z1950⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6624 u58 58),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z500,(R Z4532 u93 93),(R Z7710 u58 58),Z500⟩,⟨(R u30 Z1308 30),(R Z5126 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u43 Z2211 43),(R Z5714 u93 93),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3255,(R (R Z6827 u58 58) u88 88),Z3255,Z3255⟩⟩,⟨⟨Z774,(R Z4788 u93 93),Z774,Z774⟩,⟨(R u30 Z1468 30),Z5222,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u109 Z2356 109),Z5988,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3548,(R Z6974 u88 88),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3682,(R Z7083 u88 88),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4817,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1575,(R Z5263 u93 93),Z1575,Z1575⟩,⟨(R u49 Z2490 49),Z6072,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z186,Z4062,(R (R Z7326 u16 16) u104 104),Z186⟩,⟨Z1019,Z4957,Z1019,Z1019⟩,⟨Z1780,Z5431,Z1780,Z1780⟩,⟨(R u120 Z2672 120),Z6384,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z348,Z4334,(R Z7509 u88 88),Z348⟩,⟨Z1174,(R Z5073 u78 78),Z1174,Z1174⟩,⟨Z1999,Z5571,Z1999,Z1999⟩,⟨(R Z2993 u126 126),(R Z6736 u88 88),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4628,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1361,(R Z5151 u78 78),Z1361,Z1361⟩,⟨(R u107 Z2238 107),Z5755,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3357,(R Z6885 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R Z7146 u104 104),Z35⟩,⟨Z926,Z4860,Z926,Z926⟩,⟨Z1591,Z5330,Z1591,Z1591⟩,⟨(R u113 Z2516 113),Z6144,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4132 u78 78),(R Z7350 u16 16),(R u65 Z226 65)⟩,⟨Z1072,(R Z4980 u93 93),Z1072,Z1072⟩,⟨Z1850,(R Z5457 u93 93),Z1850,Z1850⟩,⟨(R u120 Z2764 120),(R Z6464 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4412,(R (R Z7574 u54 54) u88 88),(R Z374 u16 16)⟩,⟨Z1204,(R Z5092 u78 78),Z1204,Z1204⟩,⟨Z2054,Z5611,Z2054,Z2054⟩,⟨(R u107 Z3042 107),(R (R Z6773 u16 16) u104 104),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z614 u92 92),Z4744,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1409 u92 92),(R Z5173 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2270 107),Z5780,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3452,(R Z6921 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R Z7200 u58 58),(R u65 Z70 65)⟩,⟨Z969,(R (R Z4910 u78 78) u93 93),Z969,Z969⟩,⟨Z1623,(R Z5370 u93 93),Z1623,Z1623⟩,⟨(R u113 Z2556 113),(R Z6238 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z276,(R Z4172 u78 78),(R (R Z7390 u16 16) u58 58),Z276⟩,⟨(R u30 Z1112 30),(R Z5007 u93 93),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z1888 u104 104),Z5496,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2820 120),(R Z6544 u92 92),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4494,(R Z7662 u88 88),(R u65 Z437 65)⟩,⟨Z1278,(R Z5110 u78 78),Z1278,Z1278⟩,⟨Z2195,Z5667,Z2195,Z2195⟩,⟨(R Z3102 u92 92),(R Z6806 u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4763 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1426,Z5207,Z1426,Z1426⟩,⟨(R u109 Z2316 109),Z5842,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3501,(R Z6959 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z158,(R Z3980 u78 78),(R Z7294 u16 16),Z158⟩,⟨Z995,Z4934,Z995,Z995⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),Z5398,(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2626,Z6300,Z2626,Z2626⟩⟩,⟨⟨Z320,Z4236,(R Z7434 u92 92),Z320⟩,⟨Z1154,Z5050,Z1154,Z1154⟩,⟨(R (R Z1967 u46 46) u54 54),(R Z5536 u93 93),(R (R Z1967 u46 46) u54 54),(R (R Z1967 u46 46) u54 54)⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R Z6676 u54 54),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4544 u93 93),(R (R Z7752 u58 58) u92 92),(R Z507 u78 78)⟩,⟨(R u30 Z1313 30),(R Z5130 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2216 43),(R Z5722 u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3262 u128 128),(R Z6841 u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z809,Z4793,Z809,Z809⟩,⟨(R u62 (R u30 Z1523 30) 62),Z5230,(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6008 u104 104),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3572,(R (R Z6978 u54 54) u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R Z7097 u92 92),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4828,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1579,Z5269,Z1579,Z1579⟩,⟨(R u49 Z2496 49),Z6084,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z190,Z4076,(R (R (R Z7333 u16 16) u88 88) u92 92),Z190⟩,⟨(R (R Z1037 u88 88) u92 92),Z4961,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u43 Z1789 43),Z5438,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2681,(R Z6404 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z352,Z4350,(R (R Z7525 u92 92) u104 104),Z352⟩,⟨Z1188,(R (R Z5077 u78 78) u93 93),Z1188,Z1188⟩,⟨Z2020,Z5588,Z2020,Z2020⟩,⟨(R Z2997 u126 126),Z6741,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4698,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1381,(R Z5157 u78 78),Z1381,Z1381⟩,⟨Z2242,Z5761,Z2242,Z2242⟩,⟨Z3382,(R Z6895 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R Z7173 u16 16),(R u1 Z41 1)⟩,⟨Z931,Z4868,Z931,Z931⟩,⟨Z1605,Z5349,Z1605,Z1605⟩,⟨(R u113 Z2520 113),Z6152,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4142 u78 78),(R (R (R Z7358 u16 16) u54 54) u92 92),(R u65 Z237 65)⟩,⟨(R Z1093 u93 93),Z4988,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1859,(R Z5463 u93 93),Z1859,Z1859⟩,⟨(R u120 Z2776 120),(R Z6476 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4430,(R Z7594 u92 92),(R Z379 u16 16)⟩,⟨Z1213,(R Z5096 u78 78),Z1213,Z1213⟩,⟨Z2062,Z5622,Z2062,Z2062⟩,⟨Z3052,Z6779,Z3052,Z3052⟩⟩,⟨⟨(R u45 Z622 45),(R Z4751 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1414,(R Z5180 u78 78),Z1414,Z1414⟩,⟨(R u107 Z2274 107),Z5797,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3462,(R Z6927 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R Z7238 u92 92),(R u1 Z91 1)⟩,⟨Z982,(R Z4915 u78 78),Z982,Z982⟩,⟨(R u30 Z1627 30),Z5375,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u49 Z2576 49),(R (R Z6248 u16 16) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z289,(R Z4188 u78 78),Z7403,Z289⟩,⟨Z1140,Z5013,Z1140,Z1140⟩,⟨(R u109 Z1918 109),Z5509,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2827,(R Z6560 u92 92),Z2827,Z2827⟩⟩,⟨⟨Z471,(R Z4514 u93 93),(R Z7668 u88 88),Z471⟩,⟨Z1290,(R (R Z5116 u78 78) u93 93),Z1290,Z1290⟩,⟨Z2199,Z5697,Z2199,Z2199⟩,⟨(R u109 Z3145 109),(R Z6812 u104 104),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z751,Z4769,Z751,Z751⟩,⟨Z1430,(R Z5211 u93 93),Z1430,Z1430⟩,⟨(R u109 Z2321 109),Z5956,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3519,Z6964,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z162,Z3996,(R (R Z7301 u16 16) u104 104),Z162⟩,⟨Z999,(R Z4941 u93 93),Z999,Z999⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5411,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2651 u56 56),Z6324,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z332,(R Z4270 u93 93),(R Z7445 u92 92),Z332⟩,⟨Z1158,(R Z5059 u78 78),Z1158,Z1158⟩,⟨Z1979,Z5542,Z1979,Z1979⟩,⟨(R u113 Z2928 113),(R (R Z6696 u54 54) u58 58),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4560,(R Z7797 u104 104),Z512⟩,⟨Z1321,(R Z5137 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2224 43),(R Z5729 u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6845 u92 92),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z813,Z4800,Z813,Z813⟩,⟨(R u62 (R u30 Z1528 30) 62),(R Z5236 u93 93),(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6024 u58 58),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3585,(R (R Z6995 u92 92) u104 104),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R Z7110 u88 88),(R u65 Z26 65)⟩,⟨Z905,(R Z4849 u93 93),Z905,Z905⟩,⟨Z1583,Z5274,Z1583,Z1583⟩,⟨(R u113 Z2508 113),(R Z6108 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z4092,(R (R (R Z7339 u16 16) u54 54) u88 88),Z194⟩,⟨Z1042,Z4967,Z1042,Z1042⟩,⟨(R u107 Z1827 107),Z5446,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2714 113),(R Z6428 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z357,Z4370,(R Z7552 u104 104),Z357⟩,⟨Z1192,(R Z5082 u78 78),Z1192,Z1192⟩,⟨(R Z2043 u104 104),(R Z5600 u93 93),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u43 Z3009 43),(R Z6764 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4733 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1397,(R Z5162 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2246 43),Z5767,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3395,Z6904,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,(R Z7181 u16 16),(R u65 Z62 65)⟩,⟨Z936,Z4886,Z936,Z936⟩,⟨Z1615,Z5356,Z1615,Z1615⟩,⟨(R u49 Z2532 49),Z6180,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z261,(R Z4150 u78 78),(R Z7372 u16 16),Z261⟩,⟨(R u30 Z1097 30),Z4993,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1873,Z5476,Z1873,Z1873⟩,⟨Z2807,(R (R Z6488 u58 58) u88 88),Z2807,Z2807⟩⟩,⟨⟨Z390,Z4460,(R Z7618 u104 104),Z390⟩,⟨(R Z1224 u56 56),(R Z5102 u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5653 u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z3070 64),(R Z6787 u104 104),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4755 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1418,(R Z5191 u78 78),Z1418,Z1418⟩,⟨(R u107 Z2278 107),Z5817,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3467,(R Z6934 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R (R Z7251 u92 92) u104 104),(R u65 Z117 65)⟩,⟨Z986,Z4921,Z986,Z986⟩,⟨(R u30 Z1636 30),Z5382,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2603 113),(R (R Z6256 u16 16) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z296,Z4208,(R Z7413 u92 92),Z296⟩,⟨(R (R Z1145 u88 88) u94 94),Z5018,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 Z1931 109),Z5516,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2833,(R Z6608 u104 104),Z2833,Z2833⟩⟩,⟨⟨Z488,(R Z4524 u93 93),(R (R (R Z7683 u54 54) u58 58) u88 88),Z488⟩,⟨Z1304,(R Z5120 u78 78),Z1304,Z1304⟩,⟨Z2203,(R Z5709 u93 93),Z2203,Z2203⟩,⟨(R u64 Z3220 64),(R Z6822 u88 88),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z758,Z4781,Z758,Z758⟩,⟨Z1434,Z5216,Z1434,Z1434⟩,⟨(R u109 Z2325 109),Z5972,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3540,Z6968,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z174,(R Z4008 u93 93),(R (R Z7308 u16 16) u88 88),Z174⟩,⟨Z1003,Z4945,Z1003,Z1003⟩,⟨Z1755,(R Z5420 u93 93),Z1755,Z1755⟩,⟨Z2662,Z6340,Z2662,Z2662⟩⟩,⟨⟨Z340,Z4296,(R Z7466 u58 58),Z340⟩,⟨Z1162,(R Z5063 u78 78),Z1162,Z1162⟩,⟨Z1989,Z5546,Z1989,Z1989⟩,⟨Z2942,(R Z6719 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z542 107),Z4580,(R (R Z7806 u58 58) u104 104),(R u107 Z542 107)⟩,⟨Z1343,(R (R Z5141 u78 78) u93 93),Z1343,Z1343⟩,⟨(R u107 Z2228 107),(R Z5738 u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6858,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z823,Z4804,Z823,Z823⟩,⟨(R u62 (R u30 Z1535 30) 62),Z5248,(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨Z2435,(R Z6040 u16 16),Z2435,Z2435⟩,⟨Z3639,(R Z7018 u54 54),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R Z7057 u16 16),(R u1 Z5 1)⟩,⟨Z828,Z4812,Z828,Z828⟩,⟨Z1572,(R Z5259 u93 93),Z1572,Z1572⟩,⟨(R Z2484 u128 128),Z6060,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z181,(R Z4052 u78 78),(R Z7321 u16 16),Z181⟩,⟨Z1008,Z4953,Z1008,Z1008⟩,⟨Z1774,Z5426,Z1774,Z1774⟩,⟨Z2668,Z6372,Z2668,Z2668⟩⟩,⟨⟨Z345,Z4322,(R (R Z7506 u88 88) u104 104),Z345⟩,⟨Z1168,(R Z5068 u78 78),Z1168,Z1168⟩,⟨Z1994,Z5563,Z1994,Z1994⟩,⟨Z2987,(R Z6732 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R u107 Z554 107),Z4604,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1357 u92 92),(R Z5148 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2235 107),(R Z5751 u93 93),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3322,(R (R Z6872 u58 58) u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R (R Z7131 u92 92) u104 104),(R u65 Z31 65)⟩,⟨Z922,(R Z4856 u93 93),Z922,Z922⟩,⟨Z1588,Z5302,Z1588,Z1588⟩,⟨(R u113 Z2513 113),(R Z6130 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4126 u78 78),(R (R Z7347 u16 16) u104 104),(R u1 Z213 1)⟩,⟨Z1067,Z4976,Z1067,Z1067⟩,⟨Z1841,Z5453,Z1841,Z1841⟩,⟨(R u113 Z2726 113),(R Z6452 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z366,Z4384,(R Z7571 u88 88),Z366⟩,⟨(R Z1197 u88 88),(R Z5089 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2050,(R Z5607 u93 93),Z2050,Z2050⟩,⟨(R u107 Z3035 107),(R (R Z6769 u16 16) u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z609,Z4741,Z609,Z609⟩,⟨Z1404,(R Z5169 u78 78),Z1404,Z1404⟩,⟨(R u43 Z2251 43),Z5774,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3436,(R Z6918 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R Z7192 u92 92),(R u65 Z67 65)⟩,⟨Z960,(R Z4907 u78 78),Z960,Z960⟩,⟨(R Z1620 u93 93),(R Z5366 u93 93),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u113 Z2553 113),Z6216,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z270,(R Z4166 u78 78),(R (R (R Z7386 u16 16) u58 58) u104 104),Z270⟩,⟨(R u30 Z1106 30),(R Z5004 u93 93),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R Z1885 u104 104),Z5489,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u120 Z2817 120),(R Z6520 u54 54),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4480,(R (R Z7647 u88 88) u92 92),(R (R Z405 u88 88) u104 104)⟩,⟨Z1255,(R Z5107 u78 78),Z1255,Z1255⟩,⟨(R (R Z2176 u46 46) u58 58),Z5664,(R (R Z2176 u46 46) u58 58),(R (R Z2176 u46 46) u58 58)⟩,⟨(R Z3099 u128 128),Z6798,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z4760 u78 78),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1423,Z5201,Z1423,Z1423⟩,⟨(R u109 Z2313 109),Z5831,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3496,Z6946,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R Z7280 u104 104),(R u65 Z130 65)⟩,⟨Z992,Z4928,Z992,Z992⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),Z5391,(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2614 113),(R Z6284 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z308,Z4224,(R Z7429 u88 88),Z308⟩,⟨Z1151,Z5039,Z1151,Z1151⟩,⟨Z1956,Z5527,Z1956,Z1956⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6640 u54 54),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z501,(R Z4534 u93 93),(R Z7741 u92 92),Z501⟩,⟨Z1309,(R (R Z5127 u78 78) u93 93),Z1309,Z1309⟩,⟨(R u43 Z2212 43),(R Z5716 u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3258 u128 128),(R Z6829 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z775,Z4789,Z775,Z775⟩,⟨(R u30 Z1471 30),Z5223,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2357 109),(R Z5992 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3550,(R Z6975 u88 88),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3683,(R Z7085 u92 92),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4823,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1576,(R Z5265 u93 93),Z1576,Z1576⟩,⟨(R u49 Z2491 49),Z6076,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z187,Z4064,(R Z7327 u16 16),Z187⟩,⟨Z1025,Z4958,Z1025,Z1025⟩,⟨Z1781,(R Z5432 u93 93),Z1781,Z1781⟩,⟨(R u120 Z2673 120),(R Z6388 u54 54),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z349,Z4336,(R (R Z7510 u58 58) u88 88),Z349⟩,⟨Z1185,(R Z5074 u78 78),Z1185,Z1185⟩,⟨Z2006,Z5574,Z2006,Z2006⟩,⟨(R Z2994 u126 126),Z6737,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z559,Z4640,Z559,Z559⟩,⟨Z1362,(R Z5152 u78 78),Z1362,Z1362⟩,⟨(R u107 Z2239 107),Z5756,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3372,Z6886,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R Z7152 u104 104),(R u1 Z36 1)⟩,⟨Z927,Z4863,Z927,Z927⟩,⟨Z1592,Z5331,Z1592,Z1592⟩,⟨(R u113 Z2517 113),(R Z6145 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4136 u78 78),(R (R Z7354 u16 16) u92 92),(R u65 Z227 65)⟩,⟨(R Z1089 u93 93),Z4981,(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1853,(R Z5458 u93 93),Z1853,Z1853⟩,⟨Z2770,(R Z6466 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z375 u16 16),Z4420,(R (R Z7576 u58 58) u88 88),(R Z375 u16 16)⟩,⟨Z1206,(R Z5093 u78 78),Z1206,Z1206⟩,⟨Z2056,Z5614,Z2056,Z2056⟩,⟨(R u107 Z3044 107),(R Z6774 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z615 u92 92),Z4745,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1410 u92 92),(R Z5175 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2271 107),Z5782,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3454,(R (R Z6922 u16 16) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R Z7203 u88 88),(R u65 Z71 65)⟩,⟨Z971,(R Z4911 u78 78),Z971,Z971⟩,⟨(R Z1624 u93 93),(R Z5372 u93 93),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u113 Z2557 113),(R Z6240 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z277,(R Z4178 u78 78),Z7398,Z277⟩,⟨Z1127,(R Z5009 u93 93),Z1127,Z1127⟩,⟨(R Z1889 u104 104),Z5500,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u120 Z2821 120),(R (R Z6548 u92 92) u104 104),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4496,(R (R Z7663 u54 54) u88 88),(R u65 Z440 65)⟩,⟨Z1279,(R Z5112 u78 78),Z1279,Z1279⟩,⟨Z2196,Z5669,Z2196,Z2196⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6808 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4765 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1427,Z5208,Z1427,Z1427⟩,⟨(R u109 Z2317 109),Z5856,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3503,Z6960,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z159,Z3984,(R (R Z7295 u16 16) u88 88),Z159⟩,⟨Z996,Z4938,Z996,Z996⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5402,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2628,(R Z6304 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z323,Z4242,Z7436,Z323⟩,⟨Z1155,Z5055,Z1155,Z1155⟩,⟨(R (R Z1969 u46 46) u54 54),(R Z5537 u93 93),(R (R Z1969 u46 46) u54 54),(R (R Z1969 u46 46) u54 54)⟩,⟨Z2893,Z6680,Z2893,Z2893⟩⟩,⟨⟨(R Z508 u78 78),(R Z4550 u93 93),(R (R Z7754 u92 92) u104 104),(R Z508 u78 78)⟩,⟨Z1315,(R Z5132 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2217 43),(R Z5724 u93 93),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3263,(R (R Z6842 u92 92) u104 104),Z3263,Z3263⟩⟩,⟨⟨Z810,Z4794,Z810,Z810⟩,⟨(R u30 Z1525 30),Z5232,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6012,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3575,(R Z6979 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R Z7101 u104 104),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4835,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1580,Z5270,Z1580,Z1580⟩,⟨(R u49 Z2499 49),(R Z6088 u54 54),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z191,(R Z4080 u93 93),(R (R Z7335 u16 16) u88 88),Z191⟩,⟨(R Z1038 u88 88),Z4963,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u107 Z1815 107),Z5442,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2694 49),(R Z6412 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z353,Z4352,(R Z7526 u92 92),Z353⟩,⟨Z1189,(R Z5078 u78 78),Z1189,Z1189⟩,⟨Z2021,Z5595,Z2021,Z2021⟩,⟨(R Z2998 u126 126),(R Z6742 u104 104),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4700,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1382,(R Z5158 u78 78),Z1382,Z1382⟩,⟨(R u43 Z2243 43),Z5762,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3388,Z6896,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R (R Z7176 u16 16) u88 88),(R u1 Z42 1)⟩,⟨Z932,Z4870,Z932,Z932⟩,⟨Z1606,(R Z5352 u93 93),Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R Z6156 u54 54),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4144 u78 78),(R (R Z7359 u16 16) u92 92),(R u65 Z239 65)⟩,⟨(R Z1094 u93 93),Z4990,(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1862,Z5473,Z1862,Z1862⟩,⟨Z2779,(R (R Z6478 u54 54) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z380,Z4448,(R Z7608 u54 54),Z380⟩,⟨Z1218,(R Z5097 u78 78),Z1218,Z1218⟩,⟨Z2064,Z5626,Z2064,Z2064⟩,⟨(R u64 Z3057 64),Z6780,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4752 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1415,(R Z5182 u78 78),Z1415,Z1415⟩,⟨(R u107 Z2275 107),Z5804,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3463,(R (R Z6928 u16 16) u54 54),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,Z7240,(R u1 Z100 1)⟩,⟨Z983,(R Z4916 u78 78),Z983,Z983⟩,⟨(R u64 (R u30 Z1629 30) 64),Z5377,(R u64 (R u30 Z1629 30) 64),(R u64 (R u30 Z1629 30) 64)⟩,⟨(R u49 Z2579 49),(R Z6252 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z292,Z4194,(R Z7405 u104 104),Z292⟩,⟨(R (R Z1142 u88 88) u94 94),Z5014,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 Z1924 109),(R Z5510 u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2828,(R (R Z6564 u58 58) u92 92),Z2828,Z2828⟩⟩,⟨⟨Z472,(R Z4516 u93 93),(R (R Z7669 u54 54) u88 88),Z472⟩,⟨Z1296,(R Z5117 u78 78),Z1296,Z1296⟩,⟨Z2200,Z5701,Z2200,Z2200⟩,⟨(R (R Z3153 u93 93) u126 126),Z6813,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z752,(R Z4773 u93 93),Z752,Z752⟩,⟨Z1431,Z5213,Z1431,Z1431⟩,⟨(R u109 Z2322 109),Z5960,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3521,(R Z6965 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z164,Z3998,(R Z7302 u16 16),Z164⟩,⟨Z1000,Z4942,Z1000,Z1000⟩,⟨Z1731,Z5416,Z1731,Z1731⟩,⟨(R u120 Z2659 120),(R Z6328 u104 104),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z334,(R Z4272 u93 93),(R (R Z7447 u92 92) u104 104),Z334⟩,⟨Z1159,(R Z5060 u78 78),Z1159,Z1159⟩,⟨Z1986,Z5543,Z1986,Z1986⟩,⟨(R u113 Z2930 113),Z6713,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4568,Z7798,(R u43 Z519 43)⟩,⟨(R u30 Z1324 30),(R (R Z5138 u78 78) u93 93),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2225 43),(R Z5732 u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3270 64),(R (R Z6846 u58 58) u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z820,Z4801,Z820,Z820⟩,⟨(R u62 (R u30 Z1529 30) 62),Z5244,(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6032,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3598,(R Z7010 u104 104),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R (R Z7112 u88 88) u104 104),(R u65 Z27 65)⟩,⟨Z906,(R Z4850 u93 93),Z906,Z906⟩,⟨Z1584,Z5276,Z1584,Z1584⟩,⟨(R u113 Z2509 113),Z6112,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4100,(R (R Z7340 u16 16) u88 88),(R u1 Z195 1)⟩,⟨Z1057,(R Z4968 u93 93),Z1057,Z1057⟩,⟨(R u107 Z1828 107),Z5447,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2718 113),Z6432,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z359,Z4372,(R (R Z7562 u54 54) u58 58),Z359⟩,⟨Z1193,(R Z5083 u78 78),Z1193,Z1193⟩,⟨(R Z2044 u104 104),(R Z5601 u93 93),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u43 Z3018 43),(R Z6765 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z591 u16 16),Z4735,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1398,(R Z5164 u78 78),Z1398,Z1398⟩,⟨(R u43 Z2247 43),Z5768,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3399,(R Z6905 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R (R Z7182 u16 16) u104 104),(R u65 Z63 65)⟩,⟨Z941,Z4902,Z941,Z941⟩,⟨Z1616,Z5360,Z1616,Z1616⟩,⟨(R u113 Z2549 113),Z6184,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z262,(R Z4152 u78 78),(R (R Z7377 u16 16) u104 104),Z262⟩,⟨Z1098,Z4994,Z1098,Z1098⟩,⟨Z1878,Z5478,Z1878,Z1878⟩,⟨(R Z2809 u56 56),(R Z6496 u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z400 u88 88),Z4468,(R (R Z7628 u54 54) u58 58),(R Z400 u88 88)⟩,⟨(R Z1225 u56 56),(R Z5103 u78 78),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5657 u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z3071 64),Z6788,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4756 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1419,Z5196,Z1419,Z1419⟩,⟨(R u45 Z2306 45),Z5818,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3488,(R Z6936 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R (R Z7255 u58 58) u92 92),(R u65 Z118 65)⟩,⟨Z988,Z4922,Z988,Z988⟩,⟨(R u64 (R u30 Z1638 30) 64),Z5383,(R u64 (R u30 Z1638 30) 64),(R u64 (R u30 Z1638 30) 64)⟩,⟨(R u113 Z2604 113),(R Z6262 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4210 u93 93),(R Z7419 u54 54),(R Z297 u78 78)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5020,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1939,Z5518,Z1939,Z1939⟩,⟨Z2839,Z6612,Z2839,Z2839⟩⟩,⟨⟨Z489,(R Z4526 u93 93),(R Z7689 u92 92),Z489⟩,⟨(R Z1305 u93 93),(R Z5121 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2204,(R Z5710 u93 93),Z2204,Z2204⟩,⟨(R Z3237 u61 61),(R (R Z6823 u88 88) u104 104),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z767,Z4783,Z767,Z767⟩,⟨Z1435,Z5217,Z1435,Z1435⟩,⟨(R u109 Z2326 109),Z5976,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3545,(R Z6969 u58 58),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z176,Z4012,(R (R Z7310 u16 16) u92 92),Z176⟩,⟨Z1004,Z4946,Z1004,Z1004⟩,⟨Z1768,Z5422,Z1768,Z1768⟩,⟨Z2663,Z6352,Z2663,Z2663⟩⟩,⟨⟨Z341,Z4314,(R Z7489 u88 88),Z341⟩,⟨Z1163,(R Z5064 u78 78),Z1163,Z1163⟩,⟨(R Z1990 u104 104),Z5548,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2975,(R Z6721 u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u107 Z545 107),Z4586,(R Z7810 u58 58),(R u107 Z545 107)⟩,⟨Z1353,(R (R Z5142 u78 78) u93 93),Z1353,Z1353⟩,⟨(R u107 Z2229 107),(R Z5740 u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6863 u104 104),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z824 u78 78),Z4805,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u62 (R u30 Z1537 30) 62),Z5253,(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6044,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3653,(R (R Z7023 u54 54) u104 104),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R (R Z7058 u16 16) u92 92),(R u1 Z8 1)⟩,⟨(R Z829 u78 78),Z4813,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1573,(R Z5260 u93 93),Z1573,Z1573⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6064 u92 92),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨Z184,Z4056,(R (R Z7322 u16 16) u92 92),Z184⟩,⟨Z1009,Z4954,Z1009,Z1009⟩,⟨Z1778,Z5428,Z1778,Z1778⟩,⟨Z2669,Z6376,Z2669,Z2669⟩⟩,⟨⟨Z346,(R Z4326 u93 93),(R Z7507 u88 88),Z346⟩,⟨Z1169,(R Z5070 u78 78),Z1169,Z1169⟩,⟨(R Z1995 u104 104),Z5565,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2988,Z6734,Z2988,Z2988⟩⟩,⟨⟨(R u107 Z556 107),Z4620,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5149 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2236 107),Z5753,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3339,(R (R Z6879 u54 54) u58 58),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7132 u92 92),(R u65 Z32 65)⟩,⟨Z923,(R Z4858 u93 93),Z923,Z923⟩,⟨Z1589,(R Z5316 u93 93),Z1589,Z1589⟩,⟨(R u113 Z2514 113),(R Z6132 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4128 u78 78),(R Z7348 u16 16),(R u65 Z221 65)⟩,⟨Z1068,Z4978,Z1068,Z1068⟩,⟨Z1847,(R Z5454 u93 93),Z1847,Z1847⟩,⟨Z2731,(R (R Z6454 u88 88) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z369,Z4400,(R (R Z7572 u88 88) u104 104),Z369⟩,⟨(R Z1198 u88 88),(R Z5090 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2051,Z5608,Z2051,Z2051⟩,⟨(R u107 Z3037 107),(R Z6771 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z612 u92 92),Z4742,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1407 u92 92),(R Z5171 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2252 43),Z5776,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3439,(R Z6919 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,Z7194,(R u65 Z68 65)⟩,⟨Z967,(R Z4908 u78 78),Z967,Z967⟩,⟨(R Z1621 u93 93),(R Z5367 u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2554 113),(R Z6220 u54 54),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z271,(R Z4168 u78 78),(R (R Z7388 u16 16) u54 54),Z271⟩,⟨Z1107,(R Z5005 u93 93),Z1107,Z1107⟩,⟨(R Z1886 u104 104),Z5491,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 Z2818 120),Z6524,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4484,(R (R Z7649 u88 88) u92 92),(R u1 Z414 1)⟩,⟨Z1275,(R Z5108 u78 78),Z1275,Z1275⟩,⟨(R Z2177 u46 46),Z5665,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6800 u104 104),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z724,(R Z4761 u78 78),Z724,Z724⟩,⟨Z1424,Z5203,Z1424,Z1424⟩,⟨(R u109 Z2314 109),Z5836,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3498,(R Z6947 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3886,(R (R Z7288 u54 54) u58 58),Z139⟩,⟨Z993,Z4929,Z993,Z993⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z5392,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2616 113),(R (R Z6288 u16 16) u58 58),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,Z4232,(R (R Z7430 u54 54) u88 88),Z309⟩,⟨Z1152,Z5044,Z1152,Z1152⟩,⟨(R (R Z1964 u46 46) u54 54),Z5531,(R (R Z1964 u46 46) u54 54),(R (R Z1964 u46 46) u54 54)⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R Z6648 u58 58),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z505,(R Z4536 u93 93),(R (R Z7742 u92 92) u104 104),Z505⟩,⟨Z1310,(R Z5128 u78 78),Z1310,Z1310⟩,⟨(R u43 Z2213 43),(R Z5719 u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3260 u128 128),(R Z6833 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z776,Z4791,Z776,Z776⟩,⟨(R u30 Z1520 30),(R Z5224 u93 93),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u109 Z2360 109),Z6000,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3553,(R (R Z6976 u88 88) u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,Z7087,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4825,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1577,(R Z5267 u93 93),Z1577,Z1577⟩,⟨(R u49 Z2492 49),(R Z6078 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z188,Z4068,(R (R Z7328 u16 16) u54 54),Z188⟩,⟨Z1031,Z4959,Z1031,Z1031⟩,⟨Z1782,Z5434,Z1782,Z1782⟩,⟨Z2674,Z6392,Z2674,Z2674⟩⟩,⟨⟨Z350,Z4344,(R Z7512 u92 92),Z350⟩,⟨Z1186,(R Z5075 u78 78),Z1186,Z1186⟩,⟨Z2017,Z5580,Z2017,Z2017⟩,⟨(R Z2995 u126 126),(R Z6738 u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z565,Z4648,Z565,Z565⟩,⟨Z1365,(R Z5154 u78 78),Z1365,Z1365⟩,⟨(R u107 Z2240 107),Z5758,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3373,(R Z6889 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R Z7158 u104 104),(R u1 Z38 1)⟩,⟨Z929,Z4865,Z929,Z929⟩,⟨Z1603,(R Z5341 u93 93),Z1603,Z1603⟩,⟨(R u113 Z2518 113),(R Z6148 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4138 u78 78),(R (R (R Z7356 u16 16) u92 92) u104 104),(R u65 Z231 65)⟩,⟨(R Z1090 u93 93),Z4982,(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1856,(R Z5459 u93 93),Z1856,Z1856⟩,⟨(R u120 Z2772 120),(R Z6468 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z376,(R Z4426 u93 93),(R (R Z7591 u92 92) u104 104),Z376⟩,⟨Z1207,(R Z5094 u78 78),Z1207,Z1207⟩,⟨Z2058,Z5616,Z2058,Z2058⟩,⟨(R u107 Z3045 107),(R (R Z6775 u16 16) u54 54),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z616 u92 92),Z4748,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1411 u92 92),(R Z5177 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2272 107),Z5787,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3458,(R Z6925 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3860,(R Z7215 u88 88),Z88⟩,⟨Z979,(R Z4912 u78 78),Z979,Z979⟩,⟨Z1625,Z5373,Z1625,Z1625⟩,⟨(R u113 Z2558 113),(R Z6244 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z283,(R Z4180 u78 78),(R Z7399 u88 88),Z283⟩,⟨Z1128,(R Z5011 u93 93),Z1128,Z1128⟩,⟨Z1890,Z5502,Z1890,Z1890⟩,⟨(R u120 Z2822 120),(R Z6552 u92 92),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z455,Z4502,(R (R Z7665 u58 58) u88 88),Z455⟩,⟨Z1283,(R Z5114 u78 78),Z1283,Z1283⟩,⟨Z2197,Z5671,Z2197,Z2197⟩,⟨(R (R Z3104 u92 92) u128 128),Z6810,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4767 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1428,Z5209,Z1428,Z1428⟩,⟨(R u109 Z2319 109),Z5861,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3506,(R Z6961 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,Z3990,(R Z7296 u16 16),Z160⟩,⟨Z997,Z4939,Z997,Z997⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5407,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2648,(R Z6312 u92 92),Z2648,Z2648⟩⟩,⟨⟨Z329,Z4260,(R Z7438 u104 104),Z329⟩,⟨Z1156,(R Z5057 u78 78),Z1156,Z1156⟩,⟨Z1975,(R Z5539 u93 93),Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R Z6684 u58 58),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4552 u93 93),(R (R Z7761 u58 58) u92 92),(R Z510 u78 78)⟩,⟨(R u30 Z1318 30),(R Z5133 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u43 Z2218 43),(R Z5726 u93 93),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6843 u92 92),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z811,Z4798,Z811,Z811⟩,⟨(R u62 (R u30 Z1526 30) 62),Z5234,(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6016 u54 54),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3578,(R (R Z6980 u58 58) u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,Z7102,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4837,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1581,Z5271,Z1581,Z1581⟩,⟨(R u113 Z2506 113),Z6092,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z192,Z4084,(R (R (R Z7337 u16 16) u88 88) u104 104),Z192⟩,⟨(R (R Z1040 u88 88) u92 92),Z4965,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u107 Z1818 107),(R Z5443 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2708 113),Z6420,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,Z4358,(R (R Z7527 u54 54) u92 92),Z354⟩,⟨Z1190,(R Z5079 u78 78),Z1190,Z1190⟩,⟨Z2022,(R Z5598 u93 93),Z2022,Z2022⟩,⟨Z2999,(R Z6754 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R Z588 u16 16),Z4708,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1383,(R Z5159 u78 78),Z1383,Z1383⟩,⟨(R u43 Z2244 43),Z5763,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3392,(R Z6897 u54 54),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R Z7177 u16 16),(R u1 Z43 1)⟩,⟨Z933,Z4878,Z933,Z933⟩,⟨Z1607,Z5353,Z1607,Z1607⟩,⟨Z2522,Z6160,Z2522,Z2522⟩⟩,⟨⟨Z244,(R (R Z4146 u78 78) u93 93),(R (R (R Z7360 u16 16) u58 58) u92 92),Z244⟩,⟨Z1095,(R Z4991 u93 93),Z1095,Z1095⟩,⟨Z1863,Z5474,Z1863,Z1863⟩,⟨(R Z2785 u126 126),(R (R Z6480 u54 54) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z381,Z4450,(R Z7612 u104 104),Z381⟩,⟨Z1222,(R Z5099 u78 78),Z1222,Z1222⟩,⟨Z2067,Z5635,Z2067,Z2067⟩,⟨(R u64 Z3059 64),(R Z6781 u88 88),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4753 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1416,(R Z5184 u78 78),Z1416,Z1416⟩,⟨(R u107 Z2276 107),Z5806,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3464,(R (R Z6930 u16 16) u58 58),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R Z7242 u104 104),(R u65 Z115 65)⟩,⟨Z984,(R Z4918 u78 78),Z984,Z984⟩,⟨Z1630,Z5379,Z1630,Z1630⟩,⟨(R u49 Z2588 49),(R (R Z6253 u16 16) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4196,Z7406,(R Z294 u78 78)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5015,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 Z1925 109),Z5511,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2830,Z6604,Z2830,Z2830⟩⟩,⟨⟨Z475,(R Z4518 u93 93),(R (R Z7673 u88 88) u104 104),Z475⟩,⟨(R Z1301 u93 93),(R Z5118 u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2201,Z5706,Z2201,Z2201⟩,⟨Z3211,(R (R Z6819 u88 88) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z753,Z4774,Z753,Z753⟩,⟨Z1432,Z5214,Z1432,Z1432⟩,⟨(R u109 Z2323 109),Z5964,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3524,Z6966,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z172,Z4004,(R (R Z7303 u16 16) u54 54),Z172⟩,⟨Z1001,Z4943,Z1001,Z1001⟩,⟨Z1742,Z5418,Z1742,Z1742⟩,⟨(R u120 Z2660 120),Z6332,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z335,Z4276,(R Z7448 u92 92),Z335⟩,⟨Z1160,(R Z5061 u78 78),Z1160,Z1160⟩,⟨Z1987,Z5544,Z1987,Z1987⟩,⟨(R u113 Z2934 113),(R Z6715 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4570,(R Z7801 u58 58),(R u43 Z522 43)⟩,⟨Z1341,(R (R Z5139 u78 78) u93 93),Z1341,Z1341⟩,⟨(R u107 Z2226 107),(R Z5733 u93 93),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 Z3274 64),Z6856,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z821,(R Z4802 u93 93),Z821,Z821⟩,⟨(R u62 (R u30 Z1532 30) 62),Z5246,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6036,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3613,(R Z7014 u58 58),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R Z7113 u88 88),(R u65 Z28 65)⟩,⟨Z908,(R Z4851 u93 93),Z908,Z908⟩,⟨Z1585,Z5286,Z1585,Z1585⟩,⟨(R u113 Z2510 113),Z6116,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4104,(R (R (R Z7341 u16 16) u58 58) u88 88),(R u1 Z200 1)⟩,⟨Z1063,Z4969,Z1063,Z1063⟩,⟨Z1833,Z5448,Z1833,Z1833⟩,⟨(R u113 Z2719 113),(R Z6436 u54 54),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,Z4376,(R Z7567 u88 88),Z360⟩,⟨Z1194,(R Z5085 u78 78),Z1194,Z1194⟩,⟨(R Z2046 u104 104),(R Z5602 u93 93),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u107 Z3028 107),(R Z6766 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z592,Z4736,Z592,Z592⟩,⟨Z1399,(R Z5165 u78 78),Z1399,Z1399⟩,⟨(R u43 Z2248 43),Z5769,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3432,Z6910,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R Z7183 u16 16),(R u65 Z64 65)⟩,⟨Z957,(R Z4904 u78 78),Z957,Z957⟩,⟨Z1617,Z5362,Z1617,Z1617⟩,⟨(R u113 Z2550 113),(R Z6188 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z263,(R Z4156 u78 78),(R (R Z7383 u16 16) u104 104),Z263⟩,⟨(R u30 Z1100 30),Z4999,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1879,Z5482,Z1879,Z1879⟩,⟨(R Z2810 u56 56),Z6504,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4470 u93 93),(R (R Z7644 u88 88) u92 92),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1226 u56 56),(R (R Z5104 u78 78) u93 93),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5658 u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3076 u58 58),Z6793,(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨Z676,(R (R Z4757 u78 78) u93 93),Z676,Z676⟩,⟨Z1420,(R Z5197 u93 93),Z1420,Z1420⟩,⟨(R u45 Z2308 45),Z5823,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3489,(R Z6940 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R Z7266 u104 104),(R u65 Z126 65)⟩,⟨Z989,Z4923,Z989,Z989⟩,⟨(R u64 (R u30 Z1640 30) 64),Z5384,(R u64 (R u30 Z1640 30) 64),(R u64 (R u30 Z1640 30) 64)⟩,⟨(R u113 Z2605 113),(R Z6264 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4212 u93 93),(R (R Z7424 u88 88) u92 92),(R Z298 u78 78)⟩,⟨Z1148,Z5023,Z1148,Z1148⟩,⟨Z1943,(R Z5521 u93 93),Z1943,Z1943⟩,⟨(R u120 Z2867 120),(R Z6616 u54 54),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z495,(R Z4528 u93 93),(R (R Z7691 u92 92) u104 104),Z495⟩,⟨(R Z1306 u93 93),(R Z5122 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2205,(R Z5711 u93 93),Z2205,Z2205⟩,⟨Z3250,(R Z6824 u88 88),Z3250,Z3250⟩⟩,⟨⟨Z772,Z4785,Z772,Z772⟩,⟨Z1439,Z5219,Z1439,Z1439⟩,⟨(R u109 Z2327 109),Z5980,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3546,(R Z6971 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z177,Z4016,(R (R Z7314 u16 16) u104 104),Z177⟩,⟨Z1005,Z4949,Z1005,Z1005⟩,⟨Z1770,Z5423,Z1770,Z1770⟩,⟨(R u120 Z2665 120),(R Z6356 u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z342,Z4316,(R Z7491 u92 92),Z342⟩,⟨Z1164,(R Z5065 u78 78),Z1164,Z1164⟩,⟨(R Z1991 u104 104),Z5550,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2976,Z6723,Z2976,Z2976⟩⟩,⟨⟨(R u107 Z547 107),Z4588,(R (R Z7821 u58 58) u104 104),(R u107 Z547 107)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5143 u78 78) u93 93),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2230 107),(R Z5742 u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3283 64),(R Z6869 u104 104),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z825 u78 78),Z4806,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u62 (R u30 Z1538 30) 62),Z5255,(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨Z2474,Z6048,Z2474,Z2474⟩,⟨Z3654,(R (R Z7025 u58 58) u104 104),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R (R Z7062 u16 16) u104 104),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4816,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1574,(R Z5262 u93 93),Z1574,Z1574⟩,⟨(R (R Z2486 u104 104) u128 128),Z6070,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨Z185,Z4060,(R Z7324 u16 16),Z185⟩,⟨Z1018,(R Z4955 u93 93),Z1018,Z1018⟩,⟨Z1779,Z5430,Z1779,Z1779⟩,⟨(R u120 Z2671 120),(R Z6380 u104 104),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z347,(R Z4328 u93 93),(R (R Z7508 u54 54) u88 88),Z347⟩,⟨Z1173,(R Z5072 u78 78),Z1173,Z1173⟩,⟨Z1996,Z5569,Z1996,Z1996⟩,⟨Z2992,Z6735,Z2992,Z2992⟩⟩,⟨⟨(R u107 Z557 107),Z4626,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1360,(R Z5150 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2237 107),Z5754,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3353,Z6884,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R (R Z7135 u58 58) u92 92),(R u65 Z34 65)⟩,⟨Z924,Z4859,Z924,Z924⟩,⟨Z1590,(R Z5329 u93 93),Z1590,Z1590⟩,⟨(R u113 Z2515 113),Z6140,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4130 u78 78),(R (R Z7349 u16 16) u54 54),(R u65 Z225 65)⟩,⟨Z1071,Z4979,Z1071,Z1071⟩,⟨Z1849,(R Z5455 u93 93),Z1849,Z1849⟩,⟨(R u120 Z2763 120),(R (R Z6456 u88 88) u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z372,Z4404,(R Z7573 u88 88),Z372⟩,⟨(R Z1199 u88 88),(R (R Z5091 u78 78) u93 93),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2053,Z5609,Z2053,Z2053⟩,⟨(R u107 Z3041 107),(R Z6772 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z613,Z4743,Z613,Z613⟩,⟨(R Z1408 u92 92),(R Z5172 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2269 107),Z5778,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3451,(R (R Z6920 u16 16) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7196 u104 104),(R u65 Z69 65)⟩,⟨Z968,(R Z4909 u78 78),Z968,Z968⟩,⟨(R Z1622 u93 93),(R Z5368 u93 93),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u113 Z2555 113),(R Z6236 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z273,(R Z4170 u78 78),(R Z7389 u16 16),Z273⟩,⟨(R u30 Z1109 30),(R Z5006 u93 93),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1887,Z5494,Z1887,Z1887⟩,⟨(R u120 Z2819 120),(R Z6540 u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4492,(R (R (R Z7650 u58 58) u88 88) u92 92),(R u65 Z434 65)⟩,⟨Z1276,(R Z5109 u78 78),Z1276,Z1276⟩,⟨(R (R Z2178 u46 46) u58 58),Z5666,(R (R Z2178 u46 46) u58 58),(R (R Z2178 u46 46) u58 58)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6801,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4762 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1425,Z5205,Z1425,Z1425⟩,⟨(R u109 Z2315 109),Z5840,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3500,(R Z6949 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3976,(R Z7293 u16 16),Z141⟩,⟨Z994,Z4931,Z994,Z994⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5396,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2617 113),Z6296,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z310,Z4234,(R (R Z7432 u58 58) u88 88),Z310⟩,⟨Z1153,Z5046,Z1153,Z1153⟩,⟨(R Z1965 u46 46),(R Z5532 u93 93),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R Z6664 u104 104),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4542 u93 93),(R (R Z7746 u58 58) u92 92),(R Z506 u78 78)⟩,⟨(R u30 Z1312 30),(R Z5129 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2214 43),(R Z5720 u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3261 u128 128),(R Z6840 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z808,Z4792,Z808,Z808⟩,⟨(R u30 Z1522 30),Z5225,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2382,(R Z6006 u104 104),Z2382,Z2382⟩,⟨Z3557,(R Z6977 u88 88),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,Z7090,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4827 u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1578,Z5268,Z1578,Z1578⟩,⟨(R u49 Z2495 49),(R Z6080 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z189,Z4072,(R (R Z7332 u16 16) u88 88),Z189⟩,⟨(R (R Z1036 u88 88) u92 92),Z4960,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1784,Z5436,Z1784,Z1784⟩,⟨Z2678,(R Z6396 u58 58),Z2678,Z2678⟩⟩,⟨⟨Z351,Z4348,(R Z7523 u92 92),Z351⟩,⟨Z1187,(R Z5076 u78 78),Z1187,Z1187⟩,⟨Z2018,(R Z5587 u93 93),Z2018,Z2018⟩,⟨Z2996,Z6740,Z2996,Z2996⟩⟩,⟨⟨Z579,Z4692,Z579,Z579⟩,⟨Z1371,(R Z5156 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2241 107),Z5760,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3378,Z6893,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R Z7163 u54 54),(R u1 Z40 1)⟩,⟨Z930,Z4867,Z930,Z930⟩,⟨Z1604,Z5342,Z1604,Z1604⟩,⟨(R u113 Z2519 113),Z6150,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4140 u78 78),(R (R Z7357 u16 16) u92 92),(R u65 Z232 65)⟩,⟨Z1091,Z4986,Z1091,Z1091⟩,⟨Z1858,(R Z5461 u93 93),Z1858,Z1858⟩,⟨(R u120 Z2773 120),(R (R Z6472 u88 88) u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4428 u93 93),(R Z7592 u92 92),(R Z378 u16 16)⟩,⟨Z1209,(R Z5095 u78 78),Z1209,Z1209⟩,⟨Z2060,Z5618,Z2060,Z2060⟩,⟨Z3047,(R (R Z6777 u16 16) u58 58),Z3047,Z3047⟩⟩,⟨⟨(R Z617 u92 92),Z4750,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1412,(R Z5178 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2273 107),Z5790,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3460,(R (R Z6926 u16 16) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R (R Z7228 u88 88) u92 92),(R u1 Z89 1)⟩,⟨Z980,(R Z4913 u78 78),Z980,Z980⟩,⟨(R u30 Z1626 30),Z5374,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨Z2575,(R (R Z6246 u16 16) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z285,(R Z4186 u78 78),(R Z7401 u92 92),Z285⟩,⟨Z1131,Z5012,Z1131,Z1131⟩,⟨(R u45 Z1892 45),Z5507,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2823 120),(R (R Z6556 u54 54) u92 92),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z459,Z4512,(R (R Z7667 u88 88) u104 104),Z459⟩,⟨Z1284,(R Z5115 u78 78),Z1284,Z1284⟩,⟨Z2198,Z5681,Z2198,Z2198⟩,⟨(R u109 Z3143 109),Z6811,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z750,Z4768,Z750,Z750⟩,⟨Z1429,Z5210,Z1429,Z1429⟩,⟨(R u109 Z2320 109),Z5867,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3517,Z6963,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z161,Z3992,(R (R Z7297 u16 16) u92 92),Z161⟩,⟨Z998,Z4940,Z998,Z998⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5409,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2650 u56 56),Z6320,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z330,Z4268,(R Z7442 u58 58),Z330⟩,⟨Z1157,(R Z5058 u78 78),Z1157,Z1157⟩,⟨Z1976,(R Z5541 u93 93),Z1976,Z1976⟩,⟨(R u113 Z2924 113),(R Z6692 u54 54),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4556,(R (R (R Z7764 u54 54) u58 58) u92 92),(R Z511 u78 78)⟩,⟨(R u30 Z1319 30),(R Z5135 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u43 Z2223 43),(R Z5727 u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z6844 u54 54) u92 92),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z812,Z4799,Z812,Z812⟩,⟨(R u30 Z1527 30),Z5235,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6020,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3581,(R Z6993 u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R (R Z7108 u88 88) u92 92),(R u65 Z25 65)⟩,⟨Z904,Z4839,Z904,Z904⟩,⟨Z1582,Z5272,Z1582,Z1582⟩,⟨(R u113 Z2507 113),(R Z6096 u58 58),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z193,Z4088,(R (R Z7338 u16 16) u88 88),Z193⟩,⟨(R (R Z1041 u88 88) u92 92),Z4966,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u107 Z1819 107),Z5445,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2712 113),Z6424,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z356,Z4360,(R (R Z7529 u58 58) u92 92),Z356⟩,⟨Z1191,(R Z5080 u78 78),Z1191,Z1191⟩,⟨Z2041,(R Z5599 u93 93),Z2041,Z2041⟩,⟨(R u43 Z3005 43),(R Z6758 u104 104),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z589,Z4728,Z589,Z589⟩,⟨Z1385,(R Z5160 u78 78),Z1385,Z1385⟩,⟨(R u43 Z2245 43),Z5765,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3394,(R Z6901 u16 16),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R (R Z7178 u16 16) u92 92),(R u1 Z45 1)⟩,⟨Z934,Z4880,Z934,Z934⟩,⟨Z1608,Z5354,Z1608,Z1608⟩,⟨(R u49 Z2526 49),(R Z6172 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,(R (R Z4148 u78 78) u93 93),(R (R Z7371 u16 16) u104 104),Z247⟩,⟨Z1096,Z4992,Z1096,Z1096⟩,⟨Z1867,Z5475,Z1867,Z1867⟩,⟨Z2787,(R Z6484 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z384,Z4458,Z7613,Z384⟩,⟨(R Z1223 u56 56),(R Z5101 u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5651,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3061,(R Z6783 u92 92),Z3061,Z3061⟩⟩,⟨⟨(R u109 Z657 109),(R Z4754 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1417,(R Z5186 u78 78),Z1417,Z1417⟩,⟨(R u107 Z2277 107),Z5810,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3465,Z6933,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R Z7249 u92 92),(R u65 Z116 65)⟩,⟨Z985,(R Z4920 u78 78),Z985,Z985⟩,⟨(R u64 Z1634 64),Z5381,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2602 113),(R (R Z6254 u16 16) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4206,(R Z7411 u88 88),(R Z295 u78 78)⟩,⟨(R Z1144 u88 88),Z5016,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1930 109),Z5512,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2831,(R Z6605 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z478,(R Z4520 u93 93),(R (R (R Z7674 u54 54) u88 88) u104 104),Z478⟩,⟨(R Z1302 u93 93),(R Z5119 u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2202,(R Z5708 u93 93),Z2202,Z2202⟩,⟨(R u64 Z3216 64),(R Z6821 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z755,Z4776,Z755,Z755⟩,⟨Z1433,Z5215,Z1433,Z1433⟩,⟨(R u109 Z2324 109),(R Z5968 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3525,(R Z6967 u54 54),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z173,(R Z4006 u93 93),(R (R Z7305 u16 16) u58 58),Z173⟩,⟨Z1002,Z4944,Z1002,Z1002⟩,⟨Z1754,Z5419,Z1754,Z1754⟩,⟨(R u120 Z2661 120),(R Z6336 u54 54),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z336,Z4280,(R (R Z7451 u58 58) u92 92),Z336⟩,⟨Z1161,(R (R Z5062 u78 78) u93 93),Z1161,Z1161⟩,⟨Z1988,Z5545,Z1988,Z1988⟩,⟨(R u113 Z2937 113),Z6718,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4572,(R Z7803 u104 104),(R u43 Z531 43)⟩,⟨Z1342,(R (R Z5140 u78 78) u93 93),Z1342,Z1342⟩,⟨(R u107 Z2227 107),(R Z5735 u93 93),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6857 u104 104),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z822,Z4803,Z822,Z822⟩,⟨(R u62 (R u30 Z1534 30) 62),(R Z5247 u93 93),(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6038 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3620,(R Z7016 u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3721,(R (R Z7114 u54 54) u88 88),(R u65 Z29 65)⟩,⟨Z920,(R Z4853 u93 93),Z920,Z920⟩,⟨Z1586,Z5295,Z1586,Z1586⟩,⟨(R u113 Z2511 113),Z6120,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4120,(R (R Z7343 u16 16) u92 92),(R u1 Z206 1)⟩,⟨Z1064,Z4970,Z1064,Z1064⟩,⟨Z1837,Z5449,Z1837,Z1837⟩,⟨(R u113 Z2720 113),Z6440,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z363,(R Z4378 u93 93),(R (R Z7568 u88 88) u92 92),Z363⟩,⟨(R Z1195 u88 88),(R Z5087 u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2047 u104 104),(R Z5603 u93 93),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u107 Z3031 107),(R (R Z6767 u16 16) u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z596,Z4737,Z596,Z596⟩,⟨Z1400,(R Z5166 u78 78),Z1400,Z1400⟩,⟨(R u43 Z2249 43),Z5771,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3433,(R Z6911 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R Z7190 u88 88),(R u65 Z65 65)⟩,⟨Z958,(R Z4905 u78 78),Z958,Z958⟩,⟨Z1618,(R Z5363 u93 93),Z1618,Z1618⟩,⟨(R u113 Z2551 113),(R Z6196 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z267,(R Z4160 u78 78),(R (R (R Z7384 u16 16) u54 54) u104 104),Z267⟩,⟨Z1101,(R Z5002 u93 93),Z1101,Z1101⟩,⟨Z1883,Z5483,Z1883,Z1883⟩,⟨(R u120 Z2815 120),Z6508,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4472 u93 93),(R (R Z7645 u88 88) u92 92),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1227 u56 56),(R Z5105 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5660 u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3080,(R Z6794 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u30 Z677 30),(R Z4758 u78 78),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1421,Z5199,Z1421,Z1421⟩,⟨(R u45 Z2310 45),Z5825,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3491,(R Z6942 u54 54),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R Z7270 u58 58),(R u65 Z127 65)⟩,⟨Z990,(R Z4926 u93 93),Z990,Z990⟩,⟨(R u64 Z1643 64),Z5385,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2612 113),(R Z6276 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4216,(R Z7426 u88 88),(R Z299 u78 78)⟩,⟨Z1149,Z5026,Z1149,Z1149⟩,⟨Z1947,Z5522,Z1947,Z1947⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),Z6620,(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z499,(R Z4530 u93 93),(R (R Z7695 u58 58) u92 92),Z499⟩,⟨Z1307,(R Z5124 u78 78),Z1307,Z1307⟩,⟨Z2206,(R Z5712 u93 93),Z2206,Z2206⟩,⟨Z3252,(R (R Z6825 u54 54) u88 88),Z3252,Z3252⟩⟩,⟨⟨Z773,Z4787,Z773,Z773⟩,⟨(R u30 Z1467 30),Z5221,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u109 Z2328 109),(R Z5984 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3547,(R (R Z6972 u88 88) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z178,Z4020,(R Z7315 u16 16),Z178⟩,⟨Z1006,Z4951,Z1006,Z1006⟩,⟨Z1771,Z5424,Z1771,Z1771⟩,⟨(R u120 Z2666 120),Z6360,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z343,Z4318,(R (R Z7502 u88 88) u92 92),Z343⟩,⟨Z1166,(R Z5066 u78 78),Z1166,Z1166⟩,⟨(R Z1992 u104 104),Z5556,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2982,Z6724,Z2982,Z2982⟩⟩,⟨⟨(R u107 Z548 107),Z4592,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5145 u78 78) u93 93),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2232 107),(R Z5744 u93 93),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3318,(R (R Z6870 u54 54) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z826 u78 78),Z4808,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u62 (R u30 Z1539 30) 62),Z5257,(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6052,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3656,(R (R Z7032 u54 54) u58 58),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32450 ok32450)
