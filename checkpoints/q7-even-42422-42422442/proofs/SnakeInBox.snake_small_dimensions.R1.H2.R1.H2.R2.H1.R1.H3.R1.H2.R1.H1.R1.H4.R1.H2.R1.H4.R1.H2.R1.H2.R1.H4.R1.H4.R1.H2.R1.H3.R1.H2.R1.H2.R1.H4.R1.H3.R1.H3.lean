import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s24200 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954857689941966892) (lf 57349) (lf 57349)) (node (lf 8633913991695816810658) (lf 95662612267036) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 53331750395921) (lf 9371954912317672259668) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846332141) (lf 7231889378995314442276) (lf 16846332141) (lf 16846332141))) (node (node (lf 900799099506311300) (lf 837748699420622864) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318524477583) (lf 954849988058726430) (lf 97318524477583) (lf 97318524477583)) (node (lf 1007699) (lf 6272523563778688778248) (lf 1007699) (lf 1007699)) (node (lf 3227943) (lf 1098971775351881770) (lf 3227943) (lf 3227943))) (node (node (lf 10035389090457605734408) (lf 7822320286348798918672) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 33539064422427) (lf 123151745384488) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876069) (lf 666609714691473420) (lf 1876069) (lf 1876069)) (lf 3490145)) (node (node (lf 105014166282383) (lf 1144009971319816216) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729796874309) (lf 8265042160611307880494) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584176538181550126) (lf 765690006005432334) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 13086556184))) (node (node (node (lf 1335431) (lf 107214061633582) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 1008908577555300380) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327672045589) (lf 116009215295500) (lf 64327672045589) (lf 64327672045589)) (node (lf 1148553160883421374) (lf 8560090981101837107236) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 24740957921293) (lf 954842291477118992) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715651750) (lf 1144001175227039774) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663131) (lf 792721504474628104) (lf 1663131) (lf 1663131)) (node (lf 3277107) (lf 8560145030894435418160) (lf 3277107) (lf 3277107))) (node (node (lf 7674638256168252850312) (lf 2684583960) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 34638576148511) (lf 9371729710346070769708) (lf 34638576148511) (lf 34638576148511)) (node (lf 15906676933) (lf 8560027917512914272268) (lf 15906676933) (lf 15906676933)) (lf 3260783)) (node (node (lf 1368227) (lf 1144024264971190296) (lf 1368227) (lf 1368227)) (node (lf 119311039013001) (lf 1144016568389681206) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927441) (lf 747678906030800916) (lf 16040927441) (lf 16040927441)) (lf 13086556188))) (node (node (node (lf 2483200005) (lf 954870335869190202) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577765) (lf 1008922871206674460) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038938879508502) (lf 122607358967856) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3293455) (lf 792724797909237798) (lf 3293455) (lf 3293455))) (node (node (lf 43433863553039) (lf 954842291477217296) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702701) (lf 1008900880973791272) (lf 11879702701) (lf 11879702701)) (node (lf 778271) (lf 8560036922513145774088) (lf 778271) (lf 778271)) (node (lf 3293511) (lf 1098992666072973372) (lf 3293511) (lf 3293511))) (node (node (lf 10671546503) (lf 86866519113752) (lf 10671546503) (lf 10671546503)) (node (lf 105015911243935) (lf 7822320301741961707564) (lf 105015911243935) (lf 105015911243935)) (node (lf 15503777959) (lf 8560054939110678544396) (lf 15503777959) (lf 15503777959)) (lf 3187075)) (node (node (lf 88859811120682653817520134) (lf 783713199668314140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551661581) (lf 139646433427510) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 855775199403425830) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 139651063988252))) (node (node (node (lf 2617368583) (lf 139651063988300) (lf 2617368583) (lf 2617368583)) (node (lf 61027123601455) (lf 7379472335485979164702) (lf 61027123601455) (lf 61027123601455)) (node (lf 5973385289) (lf 1044957720237375526) (lf 5973385289) (lf 5973385289)) (node (lf 3440925) (lf 7010555475006696325162) (lf 3440925) (lf 3440925))) (node (node (lf 7600842271574581174406) (lf 783705505100316688) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1466517) (lf 8053506088) (lf 1466517) (lf 1466517)) (node (lf 942183) (lf 7674701293364533772296) (lf 942183) (lf 942183)) (lf 3473749)) (node (node (lf 12550660251) (lf 783720896249823256) (lf 12550660251) (lf 12550660251)) (node (lf 97926681079912863791333380) (lf 1008900882584829996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943787) (lf 1044912086343712780) (lf 16040943787) (lf 16040943787)) (lf 107212047712272)) (node (node (lf 57727112224777) (lf 116553870016540) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858300559) (lf 7822347338732888768584) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114783987) (lf 127554087092284) (lf 17114783987) (lf 17114783987)) (lf 94568939094056)))) (node (node (node (node (lf 90119) (lf 94568939716652) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 95665565057052) (lf 1417261) (lf 1417261)) (node (lf 114912858284177) (lf 1004392885984198664) (lf 114912858284177) (lf 114912858284177)) (node (lf 16779215068) (lf 8781415881189735350308) (lf 16779215068) (lf 16779215068))) (node (node (lf 109960827576452) (lf 954842291477086224) (lf 109960827576452) (lf 109960827576452)) (node (lf 131403519221903) (lf 837756397210255390) (lf 131403519221903) (lf 131403519221903)) (node (lf 1007643) (lf 7231754255613330292744) (lf 1007643) (lf 1007643)) (node (lf 3162411) (lf 7010564485504485965872) (lf 3162411) (lf 3162411))) (node (node (lf 88520417992841) (lf 1008885487811264528) (lf 88520417992841) (lf 88520417992841)) (node (lf 855786745484361882) (lf 1008922871206674472) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047258149) (lf 87970325954572) (lf 7047258149) (lf 7047258149)) (lf 3309923)) (node (node (lf 8191210140627843072142) (lf 123151745204248) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877828) (lf 1144009971320061998) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17114718439) (lf 1044913185855340558) (lf 17114718439) (lf 17114718439)) (lf 13086670872))) (node (node (node (lf 1597579) (lf 13086851126) (lf 1597579) (lf 1597579)) (node (lf 59926672416781) (lf 954873077803057180) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762974726248130400632852) (lf 1004399483322499084) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 25770836064) (lf 936838887815741476) (lf 25770836064) (lf 25770836064))) (node (node (lf 42334217805837) (lf 711647908646338576) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 8265096195010743402526) (lf 1450033) (lf 1450033)) (node (lf 6510321749) (lf 6125057697579801018376) (lf 6510321749) (lf 6510321749)) (node (lf 3506487) (lf 8560226095687728234544) (lf 3506487) (lf 3506487))) (node (node (lf 1220629) (lf 109955994845208) (lf 1220629) (lf 1220629)) (node (lf 69823216705567) (lf 927836086473244716) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369543845) (lf 6272640659568023879692) (lf 15369543845) (lf 15369543845)) (lf 3178869)) (node (node (lf 10773096719422698307588) (lf 139646433067032) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7969930299079227113608) (lf 116553870311478) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906709681) (lf 7674728321559367811092) (lf 15906709681) (lf 15906709681)) (lf 10939187228))) (node (node (node (lf 10000343173) (lf 109964249628744) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693907620) (lf 1144037459110920220) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 2023641) (lf 127558315409512) (lf 2023641) (lf 2023641)) (node (lf 3522833) (lf 8781442903887011250214) (lf 3522833) (lf 3522833))) (node (node (lf 113809185431691) (lf 6420241635954756255760) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879686289) (lf 837765192095219752) (lf 11879686289) (lf 11879686289)) (node (lf 1826975) (lf 7674611221371986198536) (lf 1826975) (lf 1826975)) (lf 3457353)) (node (node (lf 1261056275853262868) (lf 1144001175226662936) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1564849) (lf 927836086473424940) (lf 1564849) (lf 1564849)) (node (lf 108807751456828358694338600) (lf 7010555458514021908492) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3383707)) (node (node (lf 126455515504802) (lf 927828389891653660) (lf 126455515504802) (lf 126455515504802)) (node (lf 100344827939109294114897932) (lf 954865381221695546) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1675405039932162148) (lf 1098969579281874982) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 107212987351070))) (node (node (node (lf 11208302727) (lf 1144027568137027662) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 8264916051025648255006) (lf 61026049810471) (lf 61026049810471)) (node (lf 8120967257) (lf 1004407182319927344) (lf 8120967257) (lf 8120967257)) (node (lf 3440927) (lf 8707655929791062081578) (lf 3440927) (lf 3440927))) (node (node (lf 26939175854093) (lf 783705508053106704) (lf 26939175854093) (lf 26939175854093)) (node (lf 1351829) (lf 927843783054671912) (lf 1351829) (lf 1351829)) (node (lf 1925349) (lf 8781587002582412951560) (lf 1925349) (lf 1925349)) (lf 3473751)) (node (node (lf 33537050976269) (lf 94563100622872) (lf 33537050976269) (lf 33537050976269)) (node (lf 954873085387358340) (lf 900815587817996334) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1639370194860933164) (lf 8560145011103226118156) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 107212047826960)) (node (node (lf 90067113590792198824411146) (lf 783720896249823260) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8781650092566125297806) (lf 1008916275747618888) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121131113) (lf 1044939577892864062) (lf 8121131113) (lf 8121131113)) (lf 13086670888)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95668450803758) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416811) (lf 113254932594716) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027399313) (lf 74772361216008) (lf 14027399313) (lf 14027399313)) (node (lf 2089087) (lf 7231916400593078714404) (lf 2089087) (lf 2089087))) (node (node (lf 9597722763) (lf 711647907975233552) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904783) (lf 837756400163045406) (lf 105015105904783) (lf 105015105904783)) (node (lf 1810635) (lf 720654014831771656) (lf 1810635) (lf 1810635)) (node (lf 3309867) (lf 855780690384879664) (lf 3309867) (lf 3309867))) (node (node (lf 88520417976457) (lf 9371873810140984098832) (lf 88520417976457) (lf 88520417976457)) (node (lf 1126002723126591642) (lf 1144037459110920232) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852564549) (lf 6125057699778824273932) (lf 7852564549) (lf 7852564549)) (lf 3309929)) (node (node (lf 15100813471) (lf 102259682131992) (lf 15100813471) (lf 15100813471)) (node (lf 128106595147973) (lf 954858786567913518) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114718383) (lf 765699907515662356) (lf 17114718383) (lf 17114718383)) (lf 113262784528408))) (node (node (node (lf 1089541) (lf 10939727926) (lf 1089541) (lf 1089541)) (node (lf 59927477723149) (lf 116553870311452) (lf 59927477723149) (lf 59927477723149)) (node (lf 9003002018649834406036) (lf 950363984375562252) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 1098968476816998436) (lf 3318163) (lf 3318163))) (node (node (lf 79174300680324) (lf 7822131135164449013776) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941055115281) (lf 1144001175227400222) (lf 26941055115281) (lf 26941055115281)) (node (lf 6241820701) (lf 7674584199774221926408) (lf 6241820701) (lf 6241820701)) (node (lf 3326269) (lf 936853181466918972) (lf 3326269) (lf 3326269))) (node (node (lf 14295408773) (lf 123151744991256) (lf 14295408773) (lf 14295408773)) (node (lf 69823216607263) (lf 1144008871808253996) (lf 69823216607263) (lf 69823216607263)) (node (lf 7449927751) (lf 8707610877302113878028) (lf 7449927751) (lf 7449927751)) (lf 3252619)) (node (node (lf 10773348923200854310916) (lf 1144027563506122776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 1008919572671742006) (lf 1663051) (lf 1663051)) (node (lf 130857723297968) (lf 90170691387428) (lf 130857723297968) (lf 130857723297968)) (lf 109964249595932))) (node (node (node (lf 11074117765) (lf 109964249989192) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 86865042800670) (lf 1433647) (lf 1433647)) (node (lf 1827015) (lf 116009483075620) (lf 1827015) (lf 1827015)) (node (lf 3375385) (lf 882796790993616934) (lf 3375385) (lf 3375385))) (node (node (lf 113811198713999) (lf 774698305845559312) (lf 113811198713999) (lf 113811198713999)) (node (lf 1466419) (lf 954858784151683112) (lf 1466419) (lf 1466419)) (node (lf 123709622460577) (lf 8560081958509419560968) (lf 123709622460577) (lf 123709622460577)) (lf 3457357)) (node (node (lf 1269787) (lf 102258474024984) (lf 1269787) (lf 1269787)) (node (lf 12752126112) (lf 1144008871808434220) (lf 12752126112) (lf 12752126112)) (node (lf 1925227) (lf 8707655913298387664908) (lf 1925227) (lf 1925227)) (lf 3506559)) (node (node (lf 26940786663461) (lf 1144001175226662940) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028197556295) (lf 8265096210403906191418) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007283) (lf 882798996190953514) (lf 2007283) (lf 2007283)) (lf 927848736225869854))) (node (node (node (lf 1122313) (lf 1144030866671910996) (lf 1122313) (lf 1122313)) (node (lf 61027123585063) (lf 6862972508620426952734) (lf 61027123585063) (lf 61027123585063)) (node (lf 8120901657) (lf 129757338239036) (lf 8120901657) (lf 8120901657)) (node (lf 3178789) (lf 8560090984400371990570) (lf 3178789) (lf 3178789))) (node (node (lf 44533509398543) (lf 954842291477331984) (lf 44533509398543) (lf 44533509398543)) (node (lf 134152365310100) (lf 1144016568389681192) (lf 134152365310100) (lf 134152365310100)) (node (lf 1990887) (lf 6493893502061884063756) (lf 1990887) (lf 1990887)) (lf 3391835)) (node (node (lf 85837127663780156267462668) (lf 94566053412888) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5302198343) (lf 1144009971319881774) (lf 5302198343) (lf 5302198343)) (node (lf 15906676909) (lf 747685508603494414) (lf 15906676909) (lf 15906676909)) (lf 107212048007184)) (node (node (lf 90068884532267569981440010) (lf 94563100622876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535523156041) (lf 1008922871206674508) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523833403) (lf 6494001601647080685604) (lf 8523833403) (lf 8523833403)) (lf 116561319460904)))) (node (node (node (node (lf 1335429) (lf 927848737299611694) (lf 1335429) (lf 1335429)) (node (lf 33538124898317) (lf 139646432886812) (lf 33538124898317) (lf 33538124898317)) (node (lf 1745107) (lf 1004417075240370184) (lf 1745107) (lf 1745107)) (node (lf 140204310388927) (lf 8781442902787499622436) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11476787339) (lf 837748699420655632) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746023) (lf 900806794946347038) (lf 131404458746023) (lf 131404458746023)) (node (lf 1826971) (lf 720657313366704136) (lf 1826971) (lf 1826971)) (node (lf 3244337) (lf 1062946276330930224) (lf 3244337) (lf 3244337))) (node (node (lf 114909770817673) (lf 1008885489422041104) (lf 114909770817673) (lf 114909770817673)) (node (lf 173726931304492) (lf 7600842279266732589100) (lf 173726931304492) (lf 173726931304492)) (node (lf 16443580645) (lf 738667308729532428) (lf 16443580645) (lf 16443580645)) (lf 3342701)) (node (node (lf 319523) (lf 1144016568389681176) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 1144009971320422446) (lf 114912455598217) (lf 114912455598217)) (node (lf 9372022478413690945710) (lf 882793497827508244) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 13087211544))) (node (node (node (lf 4630585349) (lf 900827140340645946) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 954876376337989660) (lf 95119232770189) (lf 95119232770189)) (node (lf 680007) (lf 1004407180038225934) (lf 680007) (lf 680007)) (node (lf 3227913) (lf 6494019617145101828134) (lf 3227913) (lf 3227913))) (node (node (lf 94567664820356) (lf 783705503087001616) (lf 94567664820356) (lf 94567664820356)) (node (lf 1369121227842879504) (lf 900814488306286632) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1810645) (lf 6567788562548890320904) (lf 1810645) (lf 1810645)) (node (lf 3195205) (lf 936856480001851452) (lf 3195205) (lf 3195205))) (node (node (lf 3691192343) (lf 774706000279355416) (lf 3691192343) (lf 3691192343)) (node (lf 17114325179) (lf 8264979109117012951084) (lf 17114325179) (lf 17114325179)) (node (lf 15638257863) (lf 765688906493804556) (lf 15638257863) (lf 15638257863)) (lf 3449251)) (node (node (lf 30239724216359) (lf 123153356161048) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053955576127045770) (lf 116556286296118) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 1098968479770247204) (lf 1990771) (lf 1990771)) (lf 116559171977244))) (node (node (node (lf 13221798021) (lf 123158389325900) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060971) (lf 1008893184392364062) (lf 61026184060971) (lf 61026184060971)) (node (lf 2023575) (lf 1044957720103157796) (lf 2023575) (lf 2023575)) (node (lf 3490073) (lf 1071947978161750054) (lf 3490073) (lf 3490073))) (node (node (lf 6420178585566483398790) (lf 9371720687753653223440) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550824083) (lf 102258474139688) (lf 12550824083) (lf 12550824083)) (node (lf 843877) (lf 936823494652952584) (lf 843877) (lf 843877)) (lf 3539279)) (node (node (lf 2080595979) (lf 116553870016536) (lf 2080595979) (lf 2080595979)) (node (lf 1630403) (lf 9371873825534146887724) (lf 1630403) (lf 1630403)) (node (lf 7449960491) (lf 8707664920497642422284) (lf 7449960491) (lf 7449960491)) (lf 107212047581200)) (node (node (lf 57727649128487) (lf 102258474024988) (lf 57727649128487) (lf 57727649128487)) (node (lf 100948774286038799349235726) (lf 1144016568390189114) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023543) (lf 96767761154096) (lf 2023543) (lf 2023543)) (lf 89620801847326))) (node (node (node (lf 40134926082057) (lf 711647907975200784) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015240155307) (lf 9371729702649489375262) (lf 105015240155307) (lf 105015240155307)) (node (lf 123159866671304) (lf 5239505895649074839560) (lf 123159866671304) (lf 123159866671304)) (node (lf 3309861) (lf 936842186350624810) (lf 3309861) (lf 3309861))) (node (node (lf 44533509398537) (lf 7822257235954015617040) (lf 44533509398537) (lf 44533509398537)) (node (lf 1531963) (lf 1008916274136809512) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 720657313635139596) (lf 1925283) (lf 1925283)) (lf 3375457)) (node (node (lf 10551960982613777399822) (lf 95662612267032) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1646665) (lf 8264979110216524578862) (lf 1646665) (lf 1646665)) (node (lf 69826438094895) (lf 6272631653468280750094) (lf 69826438094895) (lf 69826438094895)) (lf 107212048367632)) (node (node (lf 129205167038635) (lf 94566053412892) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523123217) (lf 9371900865823608832078) (lf 44535523123217) (lf 44535523123217)) (node (lf 2056379) (lf 6494019616045590200356) (lf 2056379) (lf 2056379)) (lf 837764099630121004))))) (node (node (node (node (node (lf 90117) (lf 954870334929666092) (lf 90117) (lf 90117)) (node (lf 8633859947400709554314) (lf 927837185984806940) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750363153) (lf 1144030862041350228) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443613405) (lf 7674611236765148987428) (lf 16443613405) (lf 16443613405))) (node (node (lf 900799099506311300) (lf 900799095143333904) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403519221927) (lf 1008893184392478750) (lf 131403519221927) (lf 131403519221927)) (node (lf 679963) (lf 6493884492663606050824) (lf 679963) (lf 679963)) (node (lf 3260711) (lf 8560145027595900534826) (lf 3260711) (lf 3260711))) (node (node (lf 79724190736521) (lf 900799098364952592) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624059232299) (lf 8053686312) (lf 67624059232299) (lf 67624059232299)) (node (lf 7315726437) (lf 738678309214519308) (lf 7315726437) (lf 7315726437)) (lf 3514795)) (node (node (lf 8191075032088930599054) (lf 109955995058200) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120437257) (lf 954858784151928878) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718443) (lf 792711603769704462) (lf 17114718443) (lf 17114718443)) (lf 94568939094040))) (node (node (node (lf 1597575) (lf 1144021519413788718) (lf 1597575) (lf 1597575)) (node (lf 59926672416805) (lf 102262634922012) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327135043605) (lf 122606285062156) (lf 64327135043605) (lf 64327135043605)) (node (lf 9408965512754617893054) (lf 8707664933691781955620) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 42333143965709) (lf 1008885487810871312) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781442908838841073806) (lf 7822347315643144585246) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 2056347) (lf 87970057519112) (lf 2056347) (lf 2056347)) (node (lf 3359031) (lf 8707718983484380266544) (lf 3359031) (lf 3359031))) (node (node (lf 7674638256168252833928) (lf 94560953008152) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 69823216705591) (lf 837764092583657516) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906676901) (lf 8707601870102859120652) (lf 15906676901) (lf 15906676901)) (lf 3285391)) (node (node (lf 1400995) (lf 116553870311448) (lf 1400995) (lf 1400995)) (node (lf 128107132035209) (lf 1008916274136809526) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927409) (lf 6494019607249497178132) (lf 16040927409) (lf 16040927409)) (lf 94568939094044))) (node (node (node (lf 4630683653) (lf 1008913531397734458) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577741) (lf 116556286296092) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777875) (lf 14966587452) (lf 1777875) (lf 1777875)) (node (lf 3375377) (lf 7010555472807673069606) (lf 3375377) (lf 3375377))) (node (node (lf 43433863667727) (lf 1008885487810969616) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702673) (lf 94566053412904) (lf 11879702673) (lf 11879702673)) (node (lf 1843423) (lf 6494019600652427411464) (lf 1843423) (lf 1843423)) (node (lf 3342663) (lf 1071984262045827132) (lf 3342663) (lf 3342663))) (node (node (lf 86871553228934) (lf 954849988058529816) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200551866527) (lf 8265042159511796252716) (lf 140200551866527) (lf 140200551866527)) (node (lf 1908841) (lf 8707628891700623392780) (lf 1908841) (lf 1908841)) (lf 3219847)) (node (node (lf 88859811120685952352403462) (lf 86865042718748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947140) (lf 7822320309438543102010) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007157) (lf 936839992696242214) (lf 2007157) (lf 2007157)) (lf 774708756708950046))) (node (node (node (lf 4764852231) (lf 954876383787122766) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060943) (lf 774706002426953758) (lf 61026184060943) (lf 61026184060943)) (node (lf 8120901717) (lf 1004407181917274154) (lf 8120901717) (lf 8120901717)) (node (lf 3522845) (lf 7231916403891613597738) (lf 3522845) (lf 3522845))) (node (node (lf 7600842271574514024582) (lf 7600842263873569800208) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 2007219) (lf 139646432886824) (lf 2007219) (lf 2007219)) (node (lf 942187) (lf 7674728314962298044424) (lf 942187) (lf 942187)) (lf 3539285)) (node (node (lf 12550627475) (lf 94561624227864) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 9371954890327439704108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846250155) (lf 1062926485121630220) (lf 16846250155) (lf 16846250155)) (lf 774708755769425936)) (node (node (lf 57727649128457) (lf 123151745089564) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405666967695) (lf 8265096218100487585864) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114783975) (lf 129753110380604) (lf 17114783975) (lf 17114783975)) (lf 107213926793256)))) (node (node (node (node (lf 155655) (lf 107213927415852) (lf 155655) (lf 155655)) (node (lf 26941055131685) (lf 1144009971319816220) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 1004393985495842824) (lf 15101206735) (lf 15101206735)) (node (lf 16779149532) (lf 6567833613938326896676) (lf 16779149532) (lf 16779149532))) (node (node (lf 1006739467) (lf 1008885487810838544) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904807) (lf 7600896314765679738910) (lf 105015105904807) (lf 105015105904807)) (node (lf 104576584825608356753915930) (lf 7674476113383164837896) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195179) (lf 7231925414389403238448) (lf 3195179) (lf 3195179))) (node (node (lf 114908697059465) (lf 79172890886160) (lf 114908697059465) (lf 114908697059465)) (node (lf 1126004372998078634) (lf 116556286296104) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852630117) (lf 882793497290637324) (lf 7852630117) (lf 7852630117)) (lf 3178857)) (node (node (lf 8191210140077751713934) (lf 8053506072) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135164195684672269221896) (lf 7822347324439237607470) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911055) (lf 1062927584633257998) (lf 16040911055) (lf 16040911055)) (lf 107214866432024))) (node (node (node (lf 1335443) (lf 113262784528438) (lf 1335443) (lf 1335443)) (node (lf 33538124849165) (lf 1008916274136809500) (lf 33538124849165) (lf 33538124849165)) (node (lf 134704470204565) (lf 950357387305697292) (lf 134704470204565) (lf 134704470204565)) (node (lf 25770786912) (lf 1044925280483246116) (lf 25770786912) (lf 25770786912))) (node (node (lf 80999653353768227677749252) (lf 6346391609265000529936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189365801) (lf 954849990474891294) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510321741) (lf 6272631650169745866760) (lf 6510321741) (lf 6510321741)) (node (lf 3522871) (lf 9002947953457562779696) (lf 3522871) (lf 3522871))) (node (node (lf 46731190542357) (lf 5100503064) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307647519) (lf 954857684640120876) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892455) (lf 6494001588452941152268) (lf 1892455) (lf 1892455)) (lf 3228021)) (node (node (lf 10773348923201055662114) (lf 954876376337989656) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8560226109437932765320) (lf 123151745384502) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906513073) (lf 747687708834709540) (lf 15906513073) (lf 15906513073)) (lf 13086670876))) (node (node (node (lf 11074084997) (lf 927851487487967304) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907596) (lf 139646433427484) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1777815) (lf 1004393987374891044) (lf 1777815) (lf 1777815)) (node (lf 3178773) (lf 801731997163995174) (lf 3178773) (lf 3178773))) (node (node (lf 96216999387271) (lf 774698304369164304) (lf 96216999387271) (lf 96216999387271)) (node (lf 1450157) (lf 900815587817930792) (lf 1450157) (lf 1450157)) (node (lf 1843297) (lf 792708305234821128) (lf 1843297) (lf 1843297)) (lf 3375437)) (node (node (lf 10330573011789929414664) (lf 94560953106456) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564833) (lf 954857684640301100) (lf 1564833) (lf 1564833)) (node (lf 15638257865) (lf 7231916387398939181068) (lf 15638257865) (lf 15638257865)) (lf 3408255)) (node (node (lf 1035923583015338118) (lf 954849988058529820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 102262635069498) (lf 1695823) (lf 1695823)) (node (lf 1675403390463279188) (lf 792727003643379754) (lf 1675403390463279188) (lf 1675403390463279188)) (lf 878304192522305566))) (node (node (node (lf 11208351879) (lf 1008922875703066708) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585067) (lf 774706005379743774) (lf 61027123585067) (lf 61027123585067)) (node (lf 6510288921) (lf 1044957720908464176) (lf 6510288921) (lf 6510288921)) (node (lf 3473695) (lf 8781442906086034505770) (lf 3473695) (lf 3473695))) (node (node (lf 44531361898509) (lf 9371729694952907980816) (lf 44531361898509) (lf 44531361898509)) (node (lf 2007205) (lf 954865381221548072) (lf 2007205) (lf 2007205)) (node (lf 1990885) (lf 9002947931467330224136) (lf 1990885) (lf 1990885)) (lf 3490135)) (node (node (lf 10478164980977407000588) (lf 927836086473162776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026930679425286276) (lf 927837185984872494) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429720636300764741676) (lf 8707718963693170966540) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 837759150552727568)) (node (node (lf 90068884532267570048622626) (lf 94561624227868) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8781650092566125265038) (lf 954876376337989708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121032793) (lf 1044949473497514064) (lf 8121032793) (lf 8121032793)) (lf 102265520603176)))) (node (node (node (node (lf 1106053) (lf 837765199141748782) (lf 1106053) (lf 1106053)) (node (lf 33538124898341) (lf 116553870131228) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101206673) (lf 936823494854443016) (lf 15101206673) (lf 15101206673)) (node (lf 8523833455) (lf 7674638258362913259556) (lf 8523833455) (lf 8523833455))) (node (node (lf 10403029131) (lf 79167521783824) (lf 10403029131) (lf 10403029131)) (node (lf 131404458746027) (lf 9371783745845017919518) (lf 131404458746027) (lf 131404458746027)) (node (lf 2056413) (lf 6493893499862860808200) (lf 2056413) (lf 2056413)) (node (lf 3326251) (lf 882802288551755824) (lf 3326251) (lf 3326251))) (node (node (lf 114908697043081) (lf 8265096187314162008080) (lf 114908697043081) (lf 114908697043081)) (node (lf 9224227823600260169882) (lf 783720896786710572) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 6272631652368769122316) (lf 7852564517) (lf 7852564517)) (lf 3342697)) (node (node (lf 15100813457) (lf 954865381221548056) (lf 15100813457) (lf 15100813457)) (node (lf 128107132035271) (lf 9371900848231422787630) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040714415) (lf 792721505279934484) (lf 16040714415) (lf 16040714415)) (lf 116559171977240))) (node (node (node (lf 872488965) (lf 13087211574) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 123151745384476) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002017000365523092) (lf 1004407179904008204) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326211) (lf 8560145024297365651492) (lf 3326211) (lf 3326211))) (node (node (lf 774698310208405636) (lf 711647914015047696) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215841098488869093392) (lf 783720896249823272) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241755165) (lf 8560027915313891016712) (lf 6241755165) (lf 6241755165)) (node (lf 3244351) (lf 1044939574134423612) (lf 3244351) (lf 3244351))) (node (node (lf 116558232961156) (lf 8053293080) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732696719070832541742) (lf 7379535393577343860780) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 7449927719) (lf 8781397853597086302220) (lf 7449927719) (lf 7449927719)) (lf 3375481)) (node (node (lf 11611185285) (lf 1008922871206674456) (lf 11611185285) (lf 11611185285)) (node (lf 5302231115) (lf 113257751363638) (lf 5302231115) (lf 5302231115)) (node (lf 130857723101360) (lf 882795697656070180) (lf 130857723101360) (lf 130857723101360)) (lf 13086851100))) (node (node (node (lf 13221601413) (lf 1144024269602144328) (lf 13221601413) (lf 13221601413)) (node (lf 26941189349415) (lf 837756396002148382) (lf 26941189349415) (lf 26941189349415)) (node (lf 2023647) (lf 122606552842276) (lf 2023647) (lf 2023647)) (node (lf 3408153) (lf 936839987327369254) (lf 3408153) (lf 3408153))) (node (node (lf 96217938911371) (lf 7822194185559232315408) (lf 96217938911371) (lf 96217938911371)) (node (lf 11289668611578869858322) (lf 1008901980485435432) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1013431976714764496) (lf 7674647250169005228040) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359055)) (node (node (lf 2080612379) (lf 109955994943512) (lf 2080612379) (lf 2080612379)) (node (lf 565315) (lf 7822347323339725979692) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 8781442889593360089100) (lf 7449976939) (lf 7449976939)) (lf 3539327)) (node (node (lf 22542605918217) (lf 94560953106460) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556239) (lf 954865383637680186) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443547861) (lf 1062942981286101034) (lf 16443547861) (lf 16443547861)) (lf 954852741804097566))) (node (node (node (lf 22541666230281) (lf 123158389522528) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049777679) (lf 7822203200455068467230) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101272277) (lf 1004417078864248894) (lf 15101272277) (lf 15101272277)) (node (lf 3195173) (lf 8707664936990316838954) (lf 3195173) (lf 3195173))) (node (node (lf 26939175837705) (lf 79172890705936) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638307680295) (lf 109956263641128) (lf 34638307680295) (lf 34638307680295)) (node (lf 1892547) (lf 639588116927201292) (lf 1892547) (lf 1892547)) (lf 3440987)) (node (node (lf 1302559) (lf 1144008871808172056) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 7379535394676855488558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941677) (lf 792721504877281294) (lf 1941677) (lf 1941677)) (lf 954852740864573456)) (node (node (lf 102816082665643) (lf 927836086473162780) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750412365) (lf 116556286296140) (lf 53331750412365) (lf 53331750412365)) (node (lf 2089211) (lf 6567788577942053109796) (lf 2089211) (lf 2089211)) (lf 13087211560)))) (node (node (node (node (lf 1597573) (lf 1008901980485435427) (lf 1597573) (lf 1597573)) (node (lf 59927477723179) (lf 900822184887795740) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728707) (lf 1044951121154342920) (lf 1728707) (lf 1728707)) (node (lf 1148555360443678942) (lf 9002803831672416895012) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11476885643) (lf 900799095143366672) (lf 11476885643) (lf 11476885643)) (node (lf 131403384938639) (lf 954849988058906654) (lf 131403384938639) (lf 131403384938639)) (node (lf 2056403) (lf 6493920521460625080328) (lf 2056403) (lf 2056403)) (node (lf 3162419) (lf 1071953475719888944) (lf 3162419) (lf 3162419))) (node (node (lf 6493974569610265067656) (lf 9371954874934276915216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 173726931189788) (lf 7822203208151649861676) (lf 173726931189788) (lf 173726931189788)) (node (lf 15638241477) (lf 7010501415318493364236) (lf 15638241477) (lf 15638241477)) (lf 3162479)) (node (node (lf 352291) (lf 954873077803057176) (lf 352291) (lf 352291)) (node (lf 128107668906181) (lf 954865381221548086) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960233) (lf 6493992585651732906004) (lf 16040960233) (lf 16040960233)) (lf 139651063988248))) (node (node (node (lf 1409392645) (lf 102265520750650) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 1008919572671741980) (lf 130303739125925) (lf 130303739125925)) (node (lf 679959) (lf 116009483894820) (lf 679959) (lf 679959)) (node (lf 3293449) (lf 765703200144965670) (lf 3293449) (lf 3293449))) (node (node (lf 1171471) (lf 79168461406224) (lf 1171471) (lf 1171471)) (node (lf 1369121227842846736) (lf 94563100622888) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 794719) (lf 747672308961034248) (lf 794719) (lf 794719)) (node (lf 3227973) (lf 1062957271447273532) (lf 3227973) (lf 3227973))) (node (node (lf 2080563207) (lf 783713199668314136) (lf 2080563207) (lf 2080563207)) (node (lf 12819226783) (lf 837764096744439852) (lf 12819226783) (lf 12819226783)) (node (lf 15638257831) (lf 7010528436916257636364) (lf 15638257831) (lf 15638257831)) (lf 3473785)) (node (node (lf 88858040197222780681601030) (lf 1144037459110920216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162629) (lf 1144030862041055286) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852679219) (lf 765703206855852070) (lf 7852679219) (lf 7852679219)) (lf 116561319460892))) (node (node (node (lf 7231862348606289805445) (lf 10939727948) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34637904994343) (lf 1144001175226744862) (lf 34637904994343) (lf 34637904994343)) (node (lf 9076798002143725928598) (lf 1062972118612672548) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3522841) (lf 1098969576328626214) (lf 3522841) (lf 3522841))) (node (node (lf 7600770206283894702214) (lf 783705503623921680) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16308986035) (lf 109955995058216) (lf 16308986035) (lf 16308986035)) (node (lf 876645) (lf 1044909887320457224) (lf 876645) (lf 876645)) (lf 3375445)) (node (node (lf 3959676955) (lf 123151745089560) (lf 3959676955) (lf 3959676955)) (node (lf 1663171) (lf 8265096202707324796972) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 855760899175579660) (lf 7181262891) (lf 7181262891)) (lf 107212047613968)) (node (node (lf 57727112241161) (lf 109955994943516) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 954873077803089992) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523817079) (lf 1071953479075741744) (lf 8523817079) (lf 8523817079)) (lf 107212987891742))) (node (node (node (lf 79791760605864921497911300) (lf 79167521751056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318524510351) (lf 837756396002263070) (lf 97318524510351) (lf 97318524510351)) (node (lf 761939) (lf 720652915320127496) (lf 761939) (lf 761939)) (node (lf 3326245) (lf 1044928579018129450) (lf 3326245) (lf 3326245))) (node (node (lf 10035389073414974177288) (lf 837748703581650960) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 34638710399027) (lf 109959216431144) (lf 34638710399027) (lf 34638710399027)) (node (lf 1990851) (lf 6051198665889813790732) (lf 1990851) (lf 1990851)) (lf 3408225)) (node (node (lf 10551960982613777367054) (lf 954858784151683096) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120453701) (lf 837765196256067630) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584176538450182190) (lf 6493992582353198022670) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 1144021517400522768)) (node (node (lf 129204227498123) (lf 1144008871808172060) (lf 129204227498123) (lf 129204227498123)) (node (lf 53331750412305) (lf 1008919574282502222) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114816755) (lf 6567806592340562624548) (lf 17114816755) (lf 17114816755)) (lf 878304193461829676))))) (node (node (node (node (node (lf 155653) (lf 1008900885470511148) (lf 155653) (lf 155653)) (node (lf 8633913990596238000266) (lf 954858784151683100) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085573321) (lf 1144037459111116896) (lf 123709085573321) (lf 123709085573321)) (node (lf 137455329968348) (lf 8560054952304818077732) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 109960357789828) (lf 79169937670160) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015240155279) (lf 86869472100382) (lf 105015240155279) (lf 105015240155279)) (node (lf 1007691) (lf 630578718649188360) (lf 1007691) (lf 1007691)) (node (lf 3326247) (lf 8707718980185845383210) (lf 3326247) (lf 3326247))) (node (node (lf 88520417992845) (lf 9371846788543219826704) (lf 88520417992845) (lf 88520417992845)) (node (lf 34638576115755) (lf 139646433067048) (lf 34638576115755) (lf 34638576115755)) (node (lf 7852597349) (lf 765699906978791436) (lf 7852597349) (lf 7852597349)) (lf 3539297)) (node (node (lf 8191210140627843104918) (lf 5100716056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 1008901980485681198) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 7674638246268285353998) (lf 16040943823) (lf 16040943823)) (lf 107213926793240))) (node (node (node (lf 1204363) (lf 102265520603190) (lf 1204363) (lf 1204363)) (node (lf 33538393350157) (lf 1144016568389681180) (lf 33538393350157) (lf 33538393350157)) (node (lf 102762974726248130400632900) (lf 1004392886252634124) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523817057) (lf 855774093315112996) (lf 8523817057) (lf 8523817057))) (node (node (lf 42334217707533) (lf 79172890492944) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959783715651726) (lf 8265069173412979130398) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9224371956932425629850) (lf 882793497022201864) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408183) (lf 7674728336952530599984) (lf 3408183) (lf 3408183))) (node (node (lf 3422724115) (lf 95660598853656) (lf 3422724115) (lf 3422724115)) (node (lf 34638576082975) (lf 900814488306368556) (lf 34638576082975) (lf 34638576082975)) (node (lf 16443547845) (lf 8781388846397831544844) (lf 16443547845) (lf 16443547845)) (lf 3342703)) (node (node (lf 1466531) (lf 123151745384472) (lf 1466531) (lf 1466531)) (node (lf 128107668906121) (lf 109959216431158) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040730801) (lf 765693304540315668) (lf 16040730801) (lf 16040730801)) (lf 107213926793244))) (node (node (node (lf 4630814725) (lf 107214866939962) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 1144030862041055260) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827033) (lf 104464342736958) (lf 1827033) (lf 1827033)) (node (lf 3440913) (lf 7231916401692590342182) (lf 3440913) (lf 3440913))) (node (node (lf 81605370723237347941498886) (lf 79172890591248) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1450159) (lf 1144008871808172072) (lf 1450159) (lf 1450159)) (node (lf 1827023) (lf 765686707470549000) (lf 1827023) (lf 1827023)) (node (lf 3408201) (lf 1071986461069115452) (lf 3408201) (lf 3408201))) (node (node (lf 1261021641035644936) (lf 1008893184392282136) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 140200551768223) (lf 900814491527741484) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500509225) (lf 9002776796880513089548) (lf 66527500509225) (lf 66527500509225)) (lf 3416479)) (node (node (lf 127005338427527) (lf 837756396002066460) (lf 127005338427527) (lf 127005338427527)) (node (lf 100344237589254090412032012) (lf 9371846811632964010042) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528306159701) (lf 1044926383753330726) (lf 66528306159701) (lf 66528306159701)) (lf 878296495940796446))) (node (node (node (lf 2617434119) (lf 1008919579315667022) (lf 2617434119) (lf 2617434119)) (node (lf 34637770743847) (lf 7600833264370896437278) (lf 34637770743847) (lf 34637770743847)) (node (lf 5973385241) (lf 116010288382000) (lf 5973385241) (lf 5973385241)) (node (lf 3359007) (lf 7674638261661448142890) (lf 3359007) (lf 3359007))) (node (node (lf 1187857) (lf 7822203192758487072784) (lf 1187857) (lf 1187857)) (node (lf 12013838485) (lf 900822184887795752) (lf 12013838485) (lf 12013838485)) (node (lf 106994141370981130044981282) (lf 8560226073697495678984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359063)) (node (node (lf 12550627467) (lf 837764092583575576) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115943859833552900) (lf 1144008871808794668) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772246187) (lf 1071933684510588940) (lf 15772246187) (lf 15772246187)) (lf 878296495001272336)) (node (node (lf 10920688686960707141640) (lf 8053391388) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8781650092566125297862) (lf 954873080219074632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139654554599654) (lf 130852622024764) (lf 139654554599654) (lf 139654554599654)) (lf 95668450738216)))) (node (node (node (node (lf 155659) (lf 1144008874291871788) (lf 155659) (lf 155659)) (node (lf 33538393350187) (lf 109955995058204) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027448465) (lf 792708306778325000) (lf 14027448465) (lf 14027448465)) (node (lf 137455329968348) (lf 792723698397610020) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 2885787659) (lf 79172890460176) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 7822257243650597011486) (lf 96218744414351) (lf 96218744414351)) (node (lf 1827037) (lf 8559919828922833928200) (lf 1827037) (lf 1827037)) (node (lf 3244331) (lf 8560090987698906873904) (lf 3244331) (lf 3244331))) (node (node (lf 97317584773263) (lf 1143993478645645328) (lf 97317584773263) (lf 97317584773263)) (node (lf 1126004372998078618) (lf 1144030862041055272) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693637) (lf 1062937482385784844) (lf 7315693637) (lf 7315693637)) (lf 3211625)) (node (node (lf 10805829777) (lf 139646432886808) (lf 10805829777) (lf 10805829777)) (node (lf 99135754527527676485877768) (lf 8265069182209072152622) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911023) (lf 1071934784022216718) (lf 16040911023) (lf 16040911023)) (lf 109964249595928))) (node (node (node (lf 1597587) (lf 116561319460918) (lf 1597587) (lf 1597587)) (node (lf 59927477723173) (lf 109959216431132) (lf 59927477723173) (lf 59927477723173)) (node (lf 9003002018649834406084) (lf 116007872462860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3187075) (lf 1062939679261163556) (lf 3187075) (lf 3187075))) (node (node (lf 81000834017453136196747268) (lf 711647909585862672) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941189365777) (lf 9371900839435329765406) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510321693) (lf 6493992579054663139336) (lf 6510321693) (lf 6510321693)) (node (lf 3178813) (lf 1044932977064640562) (lf 3178813) (lf 3178813))) (node (node (lf 46731190509573) (lf 113254932381720) (lf 46731190509573) (lf 46731190509573)) (node (lf 69823216672815) (lf 1008900880973873196) (lf 69823216672815) (lf 69823216672815)) (node (lf 7449944167) (lf 747674507984289804) (lf 7449944167) (lf 7449944167)) (lf 3277173)) (node (node (lf 88255274378863047984037892) (lf 1008919572671741976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443769480) (lf 8053686326) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638077617) (lf 765702107344224292) (lf 15638077617) (lf 15638077617)) (lf 102265520603164))) (node (node (node (lf 13221568645) (lf 954873085252239432) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 774706000279437342) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2023635) (lf 950356289404665892) (lf 2023635) (lf 2023635)) (node (lf 3277077) (lf 8560090982201348735014) (lf 3277077) (lf 3277077))) (node (node (lf 96217938927759) (lf 6862963493724590800912) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686289) (lf 95662612267048) (lf 11879686289) (lf 11879686289)) (node (lf 12986944728738600517712) (lf 7010555456314998652936) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391821)) (node (node (lf 1261056275853262856) (lf 95660598951960) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12819243169) (lf 1008900880974053420) (lf 12819243169) (lf 12819243169)) (node (lf 15638241481) (lf 7674638245168773726220) (lf 15638241481) (lf 15638241481)) (lf 3441023)) (node (node (lf 126455045701766) (lf 1008893184392282140) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535523106831) (lf 1144016568389828666) (lf 44535523106831) (lf 44535523106831)) (node (lf 1675405039932047444) (lf 801734202898137130) (lf 1675405039932047444) (lf 1675405039932047444)) (lf 900827138461597726))) (node (node (node (lf 11208417415) (lf 1008922877850550356) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810447) (lf 9371720695450234617886) (lf 61026049810447) (lf 61026049810447)) (node (lf 8120901705) (lf 1062972119417978928) (lf 8120901705) (lf 8120901705)) (node (lf 3490079) (lf 9002803834970951778346) (lf 3490079) (lf 3490079))) (node (node (lf 26939175854089) (lf 837748699420868624) (lf 26939175854089) (lf 26939175854089)) (node (lf 2007189) (lf 1008908577555300392) (lf 2007189) (lf 2007189)) (node (lf 1876163) (lf 720654015100207116) (lf 1876163) (lf 1876163)) (lf 3539287)) (node (node (lf 10478164998020038606868) (lf 954857684640038936) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1026937276495052932) (lf 1008901980485500974) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941739) (lf 9002866868873060663308) (lf 1941739) (lf 1941739)) (lf 878304191582781456)) (node (node (lf 90068884478223274941366282) (lf 837764092583575580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 113257751363660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872496543863466164312) (lf 1098992669026058320) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 107214866432040)))) (node (node (node (node (lf 1138821) (lf 878304193596047406) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 123151745204252) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322158224) (lf 950373879711924232) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523735103) (lf 8560081973902582349860) (lf 8523735103) (lf 8523735103))) (node (node (lf 11476770955) (lf 774698303697944592) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 7822320294045380313118) (lf 131403384971407) (lf 131403384971407)) (node (lf 1810587) (lf 639585917903945736) (lf 1810587) (lf 1810587)) (node (lf 3178801) (lf 936845484885508144) (lf 3178801) (lf 3178801))) (node (node (lf 97317584773261) (lf 954842293893496848) (lf 97317584773261) (lf 97317584773261)) (node (lf 33539064438813) (lf 7379481350381815316524) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778560549) (lf 6493992581253686394892) (lf 6778560549) (lf 6778560549)) (lf 3178861)) (node (node (lf 123156108132496) (lf 1008908577555300376) (lf 123156108132496) (lf 123156108132496)) (node (lf 128106595147913) (lf 1008901982096457774) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773485231) (lf 87970862825492) (lf 140203773485231) (lf 140203773485231)) (lf 116561319460888))) (node (node (node (lf 1409359877) (lf 139648916504630) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 8053686300) (lf 97318390292621) (lf 97318390292621)) (node (lf 729159) (lf 765690007548936206) (lf 729159) (lf 729159)) (node (lf 3547567) (lf 8707718976887310499876) (lf 3547567) (lf 3547567))) (node (node (lf 94567664820362) (lf 9371657637358869921808) (lf 94567664820362) (lf 94567664820362)) (node (lf 1369121227842879528) (lf 94561624227880) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15101305045) (lf 6272640657369000624136) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 1062953972912341052) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 139646432673816) (lf 1237015) (lf 1237015)) (node (lf 12819325103) (lf 837764093791649836) (lf 12819325103) (lf 12819325103)) (node (lf 16040927463) (lf 6494019602851450667020) (lf 16040927463) (lf 16040927463)) (lf 3408249)) (node (node (lf 1026915284114751620) (lf 116556286296088) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772278987) (lf 1144027563506122806) (lf 15772278987) (lf 15772278987)) (node (lf 130857454665904) (lf 936838893184614436) (lf 130857454665904) (lf 130857454665904)) (lf 113254932439068))) (node (node (node (lf 11074183301) (lf 113260637044812) (lf 11074183301) (lf 11074183301)) (node (lf 34637904994347) (lf 900806791724859422) (lf 34637904994347) (lf 34637904994347)) (node (lf 1826967) (lf 1004407181514620964) (lf 1826967) (lf 1826967)) (node (lf 3424537) (lf 1044926379994873894) (lf 3424537) (lf 3424537))) (node (node (lf 96217938911367) (lf 8264916043329066860560) (lf 96217938911367) (lf 96217938911367)) (node (lf 11289920815357227327522) (lf 95665565057064) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1013431976714764448) (lf 8560090965708674318344) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440975)) (node (node (lf 3959660571) (lf 5100601368) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 8265069181109560524844) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 9002803818478277361676) (lf 7315742763) (lf 7315742763)) (lf 3178881)) (node (node (lf 57727112241189) (lf 95660598951964) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028197523471) (lf 9371900854828492554298) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007269) (lf 1071950180540858410) (lf 2007269) (lf 2007269)) (lf 954870333990141982))) (node (node (node (lf 40133852274697) (lf 1144037463741677664) (lf 40133852274697) (lf 40133852274697)) (node (lf 61027123585039) (lf 8264925058224903012382) (lf 61027123585039) (lf 61027123585039)) (node (lf 14564368585) (lf 1062972120357503038) (lf 14564368585) (lf 14564368585)) (node (lf 3227941) (lf 855777391849996330) (lf 3227941) (lf 3227941))) (node (node (lf 44531361882121) (lf 1143993478645465104) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544503578646) (lf 927851479636181032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990891) (lf 7674485122781442850828) (lf 1990891) (lf 1990891)) (lf 3539291)) (node (node (lf 10551960965571011592206) (lf 837765192095219736) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893181639) (lf 837765193303277614) (lf 13893181639) (lf 13893181639)) (node (lf 15906676909) (lf 87970460172302) (lf 15906676909) (lf 15906676909)) (lf 954870333050617872)) (node (node (lf 129204361732267) (lf 954857684640038940) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535523155985) (lf 1144030862041055308) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056435) (lf 747687702123823140) (lf 2056435) (lf 2056435)) (lf 139651063988264)))) (node (node (node (node (lf 1138823) (lf 1008901980485607470) (lf 1138823) (lf 1138823)) (node (lf 59926403964941) (lf 102259682131996) (lf 59926403964941) (lf 59926403964941)) (node (lf 1990867) (lf 1044957718224109576) (lf 1990867) (lf 1990867)) (node (lf 1148555360443547838) (lf 801730897652367396) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 13624500363) (lf 79169937702928) (lf 13624500363) (lf 13624500363)) (node (lf 131404458745999) (lf 1008893184392658974) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728667) (lf 7674512142180183867400) (lf 1728667) (lf 1728667)) (node (lf 3195187) (lf 1098975073886765104) (lf 3195187) (lf 3195187))) (node (node (lf 7674638247921714299016) (lf 1143993478646005776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1564735) (lf 8264925065921484406828) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 7231862344203410636812) (lf 15638241445) (lf 15638241445)) (lf 3211631)) (node (node (lf 417827) (lf 1008916274136809496) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 1008908577555300406) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960209) (lf 8560027921910960783380) (lf 16040960209) (lf 16040960209)) (lf 107212987154460))) (node (node (node (lf 2483134469) (lf 107214866579514) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 113257751363612) (lf 130303739125901) (lf 130303739125901)) (node (lf 581655) (lf 122606553661476) (lf 581655) (lf 581655)) (node (lf 3244301) (lf 7010528451209908797478) (lf 3244301) (lf 3244301))) (node (node (lf 25840603766799) (lf 79169937801232) (lf 25840603766799) (lf 25840603766799)) (node (lf 1369121227708629008) (lf 927836086473162792) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 778319) (lf 7010510420318724866056) (lf 778319) (lf 778319)) (node (lf 3260741) (lf 1044949469739221052) (lf 3260741) (lf 3260741))) (node (node (lf 3691241495) (lf 837756396002066456) (lf 3691241495) (lf 3691241495)) (node (lf 17114325167) (lf 9371783753541599313964) (lf 17114325167) (lf 17114325167)) (node (lf 16040911015) (lf 7231889365801174908940) (lf 16040911015) (lf 16040911015)) (lf 3506553)) (node (node (lf 88859811120685952419553314) (lf 86864103194652) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535388872717) (lf 123153356161078) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577896691) (lf 792724804620124198) (lf 16577896691) (lf 16577896691)) (lf 123158389325852))) (node (node (node (lf 2617319431) (lf 13087211596) (lf 2617319431) (lf 2617319431)) (node (lf 26941189316623) (lf 6420241643651337650206) (lf 26941189316623) (lf 26941189316623)) (node (lf 1777753) (lf 1004399485067329574) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 6567833617236861780010) (lf 3375389) (lf 3375389))) (node (node (lf 7600842263877932630150) (lf 6862972500923845558288) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376418857106) (lf 5100716072) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 942181) (lf 1062924286098374664) (lf 942181) (lf 942181)) (lf 3391829)) (node (node (lf 10671579283) (lf 8053391384) (lf 10671579283) (lf 10671579283)) (node (lf 1613893) (lf 954857687056285740) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 882782497342455820) (lf 16040960235) (lf 16040960235)) (lf 878288798419763216)) (node (node (lf 26940786647049) (lf 5100601372) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929432590) (lf 109959216463944) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147447) (lf 107762877497404) (lf 8121147447) (lf 8121147447)) (lf 1144003926154002462))) (node (node (node (lf 79791760605869319544422404) (lf 774698303697911824) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403519221931) (lf 900806791724974110) (lf 131403519221931) (lf 131403519221931)) (node (lf 761931) (lf 6051162634893771505672) (lf 761931) (lf 761931)) (node (lf 3162407) (lf 1062942977796046890) (lf 3162407) (lf 3162407))) (node (node (lf 10035389090457605750796) (lf 9371783738148436525072) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 34638710399019) (lf 1144024264971190312) (lf 34638710399019) (lf 34638710399019)) (node (lf 1597603) (lf 6272559594774731063308) (lf 1597603) (lf 1597603)) (lf 3440993)) (node (node (lf 86441664369572064459407374) (lf 1008901980485435416) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729259987013) (lf 9371783754641110941742) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503516619794991923246) (lf 738668408241160206) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 13086457880)) (node (node (lf 102816082649227) (lf 837765192095219740) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750395977) (lf 1144027563506466894) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114816747) (lf 765702100633337892) (lf 17114816747) (lf 17114816747)) (lf 94568939356204))))) (node (node (node (node (node (lf 548869) (lf 1008913530458210348) (lf 548869) (lf 548869)) (node (lf 8633913991695749628042) (lf 1008901980485435420) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448521) (lf 950349690455752712) (lf 14027448521) (lf 14027448521)) (node (lf 16779215084) (lf 8707628904894762926116) (lf 16779215084) (lf 16779215084))) (node (node (lf 109960827576454) (lf 927820693310210064) (lf 109960827576454) (lf 109960827576454)) (node (lf 131404458762415) (lf 1144001175226859550) (lf 131404458762415) (lf 131404458762415)) (node (lf 614427) (lf 7010393326728413020168) (lf 614427) (lf 614427)) (node (lf 3506473) (lf 801737494722134064) (lf 3506473) (lf 3506473))) (node (node (lf 114908697059469) (lf 954842291477512208) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015911276715) (lf 1144027563506122792) (lf 105015911276715) (lf 105015911276715)) (node (lf 7047258181) (lf 792721504743063564) (lf 7047258181) (lf 7047258181)) (lf 3228003)) (node (node (lf 8191210140627843104910) (lf 113254932594712) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874249) (lf 95665565302830) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943791) (lf 936826793187835918) (lf 16040943791) (lf 16040943791)) (lf 107214061027352))) (node (node (node (lf 1335435) (lf 107214866432054) (lf 1335435) (lf 1335435)) (node (lf 59927477755949) (lf 927851479636181020) (lf 59927477755949) (lf 59927477755949)) (node (lf 102762089264516544363790356) (lf 950356287794053132) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 25770836088) (lf 882795691481989156) (lf 25770836088) (lf 25770836088))) (node (node (lf 42334217674757) (lf 1143993478645252112) (lf 42334217674757) (lf 42334217674757)) (node (lf 8781505959783715618958) (lf 927828392710619166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1810525) (lf 936836692550746120) (lf 1810525) (lf 1810525)) (node (lf 3424567) (lf 8560172052492199690288) (lf 3424567) (lf 3424567))) (node (node (lf 10134659219) (lf 102258473926680) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705583) (lf 94563100704812) (lf 69823216705583) (lf 69823216705583)) (node (lf 16443547813) (lf 9002749775282748817420) (lf 16443547813) (lf 16443547813)) (lf 3482023)) (node (node (lf 1351717) (lf 8053686296) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 1144024264971190326) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709713) (lf 792714902304587796) (lf 15906709713) (lf 15906709713)) (lf 107214061027356))) (node (node (node (lf 9463472261) (lf 1144021520219095098) (lf 9463472261) (lf 9463472261)) (node (lf 792728653582860428) (lf 123153356161052) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1777863) (lf 122608298491966) (lf 1777863) (lf 1777863)) (node (lf 3457297) (lf 8560081975002093977638) (lf 3457297) (lf 3457297))) (node (node (lf 96216999387275) (lf 1143993478645350416) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879702673) (lf 95661135872040) (lf 11879702673) (lf 11879702673)) (node (lf 2089183) (lf 7010528434717234380808) (lf 2089183) (lf 2089183)) (node (lf 3424585) (lf 9003056057440805912656) (lf 3424585) (lf 3424585))) (node (node (lf 10330573011789929414664) (lf 86869471903768) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1144019321196232862) (lf 9371846803936382615596) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13282128667113555558440) (lf 792710504258076684) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359103)) (node (node (lf 95668720124038) (lf 900806791724777500) (lf 95668720124038) (lf 95668720124038)) (node (lf 100344827939109294114947084) (lf 927843783054819386) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528306045013) (lf 1071947981517602854) (lf 66528306045013) (lf 66528306045013)) (lf 89620801306654))) (node (node (node (lf 9597689991) (lf 113262784872526) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 7822194193255813709854) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510288969) (lf 122607358148656) (lf 6510288969) (lf 6510288969)) (node (lf 3408159) (lf 8560081977201117233194) (lf 3408159) (lf 3408159))) (node (node (lf 9346855575561) (lf 8264925050528321617936) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443138213) (lf 102259682132008) (lf 16443138213) (lf 16443138213)) (node (lf 1892581) (lf 8707800026287440527368) (lf 1892581) (lf 1892581)) (lf 3424599)) (node (node (lf 837756402512576650) (lf 900814488306286616) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1026937276696404162) (lf 837765192095285294) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941613) (lf 1098955282677465100) (lf 1941613) (lf 1941613)) (lf 878297594512916496)) (node (node (lf 32438747504683) (lf 139646432772124) (lf 32438747504683) (lf 32438747504683)) (node (lf 8191291231262545068174) (lf 9371900862525073948744) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147497) (lf 134151156957244) (lf 8121147497) (lf 8121147497)) (lf 10939187240)))) (node (node (node (node (lf 548883) (lf 1144021519279570988) (lf 548883) (lf 548883)) (node (lf 26941055131661) (lf 5100716060) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206729) (lf 1004399483054063624) (lf 15101206729) (lf 15101206729)) (node (lf 16376496348) (lf 7010555471708161441828) (lf 16376496348) (lf 16376496348))) (node (node (lf 2885804043) (lf 1143993478645219344) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971431) (lf 8264979101420431556638) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810643) (lf 8781280757807751200776) (lf 1810643) (lf 1810643)) (node (lf 3260715) (lf 8707664940288851722288) (lf 3260715) (lf 3260715))) (node (node (lf 114909770817679) (lf 7822347307946563190800) (lf 114909770817679) (lf 114909770817679)) (node (lf 1126004372998013082) (lf 123153356161064) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315693605) (lf 1098966279404814348) (lf 7315693605) (lf 7315693605)) (lf 3228009)) (node (node (lf 123705863954577) (lf 900822184887795736) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135754527527676485861384) (lf 8265096203806836424750) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114718415) (lf 738678309751390228) (lf 17114718415) (lf 17114718415)) (lf 13086851096))) (node (node (node (lf 7158066364012550996100) (lf 123158389325878) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 1144024264971190300) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117540287063797563540) (lf 122604942229516) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3252619) (lf 1071946878650122276) (lf 3252619) (lf 3252619))) (node (node (lf 774698310208405636) (lf 6862900443329807499280) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189333009) (lf 9371954882630858309662) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241820749) (lf 738665109706276872) (lf 6241820749) (lf 6241820749)) (node (lf 3244349) (lf 8560145031993947045938) (lf 3244349) (lf 3244349))) (node (node (lf 10182981046450943836164) (lf 116553869918232) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823216672799) (lf 94566053494828) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047274535) (lf 8560036924712169029644) (lf 7047274535) (lf 7047274535)) (lf 3309941)) (node (node (lf 10773348921001831055364) (lf 113257751363608) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560262142083443753096) (lf 139646433067062) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130857723298000) (lf 792723705108496420) (lf 130857723298000) (lf 130857723298000)) (lf 107214866432028))) (node (node (node (lf 10000375941) (lf 1008916280780783688) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693858444) (lf 783713199668396062) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728663) (lf 1004399484933111844) (lf 1728663) (lf 1728663)) (node (lf 3293461) (lf 855775192826740774) (lf 3293461) (lf 3293461))) (node (node (lf 113810124972175) (lf 7379472327789397770256) (lf 113810124972175) (lf 113810124972175)) (node (lf 1450129) (lf 927837185984806952) (lf 1450129) (lf 1450129)) (node (lf 123709890961569) (lf 7674638242969750470664) (lf 123709890961569) (lf 123709890961569)) (lf 3440973)) (node (node (lf 1261056275853246472) (lf 3624206360) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1450145) (lf 94566053675052) (lf 1450145) (lf 1450145)) (node (lf 128108541542600) (lf 8560081960708442816524) (lf 128108541542600) (lf 128108541542600)) (lf 3473791)) (node (node (lf 1035923583015338118) (lf 86869471903772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 61028331806735) (lf 7822347331036307374138) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662549) (lf 93469226270762) (lf 16443662549) (lf 16443662549)) (lf 107212987531294))) (node (node (node (lf 13356032135) (lf 116561319755860) (lf 13356032135) (lf 13356032135)) (node (lf 34637770711055) (lf 783713200205316126) (lf 34637770711055) (lf 34637770711055)) (node (lf 5973286937) (lf 122608297689148) (lf 5973286937) (lf 5973286937)) (node (lf 3522847) (lf 801734196187250730) (lf 3522847) (lf 3522847))) (node (node (lf 44531361898505) (lf 79169937915920) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443023509) (lf 102262634922024) (lf 16443023509) (lf 16443023509)) (node (lf 1925351) (lf 6124958620587021942796) (lf 1925351) (lf 1925351)) (lf 3359067)) (node (node (lf 10478164998020038606860) (lf 1008900880973791256) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630279) (lf 95665565122606) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 8781587004781436207116) (lf 1941733) (lf 1941733)) (lf 900827137522073616)) (node (node (lf 90068884532266470469812234) (lf 900814488306286620) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1712209) (lf 1144027563506122828) (lf 1712209) (lf 1712209)) (node (lf 2056315) (lf 6272640672762163413028) (lf 2056315) (lf 2056315)) (lf 113262784528424)))) (node (node (node (node (lf 1204357) (lf 107214061273134) (lf 1204357) (lf 1204357)) (node (lf 59926403964965) (lf 8053506076) (lf 59926403964965) (lf 59926403964965)) (node (lf 696403) (lf 936823495659749384) (lf 696403) (lf 696403)) (node (lf 115457101795695841518534718) (lf 8707655926492527198244) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 13624254603) (lf 783705503086903312) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 8265042151815214858270) (lf 105015105872015) (lf 105015105872015)) (node (lf 2056415) (lf 7674485120582419595272) (lf 2056415) (lf 2056415)) (node (lf 3211569) (lf 1044931877553012784) (lf 3211569) (lf 3211569))) (node (node (lf 114909770817677) (lf 9371900831738748370960) (lf 114909770817677) (lf 114909770817677)) (node (lf 1423171021246398492) (lf 783720898263105580) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 15906709733) (lf 6567779557548658819084) (lf 15906709733) (lf 15906709733)) (lf 3244397)) (node (node (lf 303139) (lf 102262634922008) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 9371954891426951331886) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773255855) (lf 855771900063236116) (lf 140203773255855) (lf 140203773255855)) (lf 123158389325848))) (node (node (node (lf 2483101701) (lf 139651063988278) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577771) (lf 139646433067036) (lf 130304007577771) (lf 130304007577771)) (node (lf 729111) (lf 792711605313208334) (lf 729111) (lf 729111)) (node (lf 3178761) (lf 9002947946860493013028) (lf 3178761) (lf 3178761))) (node (node (lf 94567463469188) (lf 774698303698042896) (lf 94567463469188) (lf 94567463469188)) (node (lf 11215841098488869093392) (lf 837764092583575592) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1843421) (lf 6494001586253917896712) (lf 1843421) (lf 1843421)) (node (lf 3547567) (lf 1071961172301299772) (lf 3547567) (lf 3547567))) (node (node (lf 2080579607) (lf 86864103194648) (lf 2080579607) (lf 2080579607)) (node (lf 12819325087) (lf 7822257251347178405932) (lf 12819325087) (lf 12819325087)) (node (lf 16577798375) (lf 6567806579146423091212) (lf 16577798375) (lf 16577798375)) (lf 3424633)) (node (node (lf 1368103) (lf 1144030862041055256) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 1008922871206674486) (lf 13893197963) (lf 13893197963)) (node (lf 129757943038128) (lf 1062939682751217700) (lf 129757943038128) (lf 129757943038128)) (lf 113262784528412))) (node (node (node (lf 13221666949) (lf 116561319460940) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349391) (lf 954849988058611742) (lf 26941189349391) (lf 26941189349391)) (node (lf 2023623) (lf 1044951123033391140) (lf 2023623) (lf 2023623)) (node (lf 3473689) (lf 1062940778772791334) (lf 3473689) (lf 3473689))) (node (node (lf 113811198828687) (lf 774698308798349328) (lf 113811198828687) (lf 113811198828687)) (node (lf 11289920815357025861650) (lf 1144009971319816232) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1013431976714698912) (lf 855758700152324104) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3457359)) (node (node (lf 2080595987) (lf 113254932480024) (lf 2080595987) (lf 2080595987)) (node (lf 1614019) (lf 927836089292013612) (lf 1614019) (lf 1614019)) (node (lf 7449960523) (lf 801717703512834060) (lf 7449960523) (lf 7449960523)) (lf 3342721)) (node (node (lf 26940786663433) (lf 3624206364) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465414) (lf 9371954898024021098554) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007253) (lf 1098971778305130538) (lf 2007253) (lf 2007253)) (lf 1008913529518686238))) (node (node (node (lf 40134926016521) (lf 139651063988344) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318524510375) (lf 783713204634501150) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101272265) (lf 1071979319612260414) (lf 15101272265) (lf 15101272265)) (node (lf 3260709) (lf 882798990016872490) (lf 3260709) (lf 3260709))) (node (node (lf 44533509398541) (lf 837748700628860944) (lf 44533509398541) (lf 44533509398541)) (node (lf 11437512784544503480342) (lf 954873077803057192) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1925315) (lf 8781289767206029213708) (lf 1925315) (lf 1925315)) (lf 3318163)) (node (node (lf 10551960982613777399830) (lf 900815587817930776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503843527) (lf 7822257252446690033710) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 1071944681774759950) (lf 1957999) (lf 1957999)) (lf 1008913528579162128)) (node (node (lf 102815948431499) (lf 1008900880973791260) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750412361) (lf 139646433427532) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056427) (lf 8560036937906308562980) (lf 2056427) (lf 2056427)) (lf 107213926875180)))) (node (node (node (node (lf 1204359) (lf 1008913530592428078) (lf 1204359) (lf 1204359)) (node (lf 33538393350181) (lf 954865381221548060) (lf 33538393350181) (lf 33538393350181)) (node (lf 1744981) (lf 639588118470705164) (lf 1744981) (lf 1744981)) (node (lf 1148555359906676926) (lf 7010564478907416199204) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1155085) (lf 927820693310242832) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 86869472280606) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 2056395) (lf 8559955857719852957704) (lf 2056395) (lf 2056395)) (node (lf 3227955) (lf 7231979457584931782704) (lf 3227955) (lf 3227955))) (node (node (lf 7674638256168252850316) (lf 86863432089624) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638576148527) (lf 783720901215895596) (lf 34638576148527) (lf 34638576148527)) (node (lf 16443613413) (lf 7674584201973245181964) (lf 16443613413) (lf 16443613413)) (lf 3244399)) (node (node (lf 1351843) (lf 109959216431128) (lf 1351843) (lf 1351843)) (node (lf 128107668971721) (lf 102262634922038) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040960177) (lf 6494001592850987663380) (lf 16040960177) (lf 16040960177)) (lf 10939072540))) (node (node (node (lf 4630618117) (lf 927848738104918074) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 1144027563506122780) (lf 97318390243469) (lf 97318390243469)) (node (lf 974871) (lf 122606687879206) (lf 974871) (lf 974871)) (node (lf 3211535) (lf 6567833615037838524454) (lf 3211535) (lf 3211535))) (node (node (lf 43432789811215) (lf 927820693310341136) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702701) (lf 954857684640038952) (lf 11879702701) (lf 11879702701)) (node (lf 1040479) (lf 7674593206973476683784) (lf 1040479) (lf 1040479)) (node (lf 3293509) (lf 1062963868517138492) (lf 3293509) (lf 3293509))) (node (node (lf 10671546515) (lf 900806791724777496) (lf 10671546515) (lf 10671546515)) (node (lf 17114325151) (lf 900814488574951468) (lf 17114325151) (lf 17114325151)) (node (lf 16577781927) (lf 7674611223571009454092) (lf 16577781927) (lf 16577781927)) (lf 3539321)) (node (node (lf 88859811084653856798556166) (lf 774706000279355420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162573) (lf 1144037459110920246) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880243) (lf 91270203015206) (lf 16577880243) (lf 16577880243)) (lf 13087211548))) (node (node (node (lf 4764803079) (lf 139648916504652) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060967) (lf 774706000950558750) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510288981) (lf 1004407181648838694) (lf 6510288981) (lf 6510288981)) (node (lf 3391773) (lf 792726996932493354) (lf 3391773) (lf 3391773))) (node (node (lf 7600842271574581174410) (lf 7379481334988652527632) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1466533) (lf 123151745204264) (lf 1466533) (lf 1466533)) (node (lf 876647) (lf 1071931485487333384) (lf 876647) (lf 876647)) (lf 3424597)) (node (node (lf 10671579275) (lf 139646432772120) (lf 10671579275) (lf 10671579275)) (node (lf 46734412161093) (lf 9371900847131911159852) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726059) (lf 936825693676208140) (lf 15906726059) (lf 15906726059)) (lf 89619861667856)) (node (node (lf 57727649128485) (lf 113254932480028) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644899552838074382) (lf 1144024264971223112) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523800631) (lf 114359947362364) (lf 8523800631) (lf 8523800631)) (lf 1144021518340046878))) (node (node (node (lf 79174032212100) (lf 783705503086870544) (lf 79174032212100) (lf 79174032212100)) (node (lf 105015240155303) (lf 86866519310366) (lf 105015240155303) (lf 105015240155303)) (node (lf 680011) (lf 6124949611188743929864) (lf 680011) (lf 680011)) (node (lf 3211559) (lf 1071950177185005610) (lf 3211559) (lf 3211559))) (node (node (lf 10035389090457605750792) (lf 900799095412162576) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 33539064487979) (lf 116553870311464) (lf 33539064487979) (lf 33539064487979)) (node (lf 8929278100447367282850) (lf 6493920523659648335884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473761)) (node (node (lf 88521357582479) (lf 95665565057048) (lf 88521357582479) (lf 88521357582479)) (node (lf 57729259986953) (lf 7822320302841473335342) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503584176538449985582) (lf 747675607495917582) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 107212987154456)) (node (node (lf 6862972516324592599178) (lf 900815587817930780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388905489) (lf 1008922872817385556) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114816699) (lf 7010528450110397169700) (lf 17114816699) (lf 17114816699)) (lf 107213927055404))))))
set_option maxRecDepth 524288 in
private def p24200 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13a40568cb100820694006812f083e108c671836d002e0b72215c23504090e4603282e1193a0b8c6758391015a32c40cb8513008206c433a87310e2e0c0c2f48ce4872316e40568cb1032e144c02081b10cee1c8c39685c8860702b465885130b4616a479b4065834a02b46588197182a3064667806503a2077c65f8ce50a76073400e801f00da0c0c16e82e105c613ac27a85bf193a33ac79780410a2606c433c854f0dee0de41c886bf19c610861a9842306c50c0e66780ad1962065c17082e3193a336467580410a26087c0d886750e621abc79840ab8d1a1cc433a81b080cb333c0328cd9015619d439886af015a32c410f8f30839f15647654065999e01940e780ad1962336410f8f2d01550c060568cb1043e065c0f68f290ab20bf47888ce8839f06941288301003a00940e784f105b90c0612881a50602073c00f806b05ba325c27a82571e4d0c0612884ef0a7a081c67482591991019666781a5197e0194128825d1dd6097c12d8c9719d2338404c8561060e081a032cccf00ca1d043388cd9015702b4658821f01560b8c67541bd8a3e02b46588031008a01046718c9d06ae10ac1b640ab832e144c0d54065997e333c16881a5015a32c40cb867d0d120b841718c9d19b233ac020821f035219d439887171e6602ac6648f3506060bf4180863d015a32c40cb8041035219dc391872d0a26305c609865b03da137c271855b037a06fc2e485cb00ca177421082f509161a943a286f08cb702b46588513032e002404681bf1916138429785cb19ca108c28b8ce300a6196a31ec0ad1962144c667821f1e4102ae0568cb1032e333c66c821f008206a433a87310e2e144c05585610abe3cda055c0ad1962065c6678cd9043e01040d486750e621abc31e8f39191605a40558c9701320814792824e9e7302b46588197199e087c02081a90cee1c8c39686750e621c5c33987430d2e144c04a8205040e08f479b8295192e018415981bf01ca13842e584230162014c6714f3799ce33a42a985688157022c07480aa9e6702b46588197199e087c64e8041035219d439886af1e653cd6344867d03d607a426f8009037d3cce17c83189e630be478b4f2f815a32c4104820b040a3322796c6730e861a5c15a4f2b8cea1cc435783189e53065c10581e89e4f081c6644f25840a08f41048c8b19b205a418d4f238b523392790cecf19cd01be03781cc8e1f1a64398870e9e3f05940b1802e9e3b066c33e8689037e00240f64f1b8ab233a2394c28d00d61ca2130c26105693c660b1830c9e2f0c6466c4f15833209440de81bf05e601846708291192d3c4e02880b68e5f3bfc15d465b883e108c7878ce28ad711d421840ad99b20bac67580ad00620144645805919c6015464e84230a2205a432d8501024a15aa32dc5bb0ad518d631a865a815b0bac05686068c6314742db45018b9604bc318872e815b0ba464e8cd905d633ac0cf8523036a08ec16f8cc9015a334c0cd82ff0b76049416b85010d3e1cc43464f1185323382303c6070926183a787c35706d90d961a983650b961af635e87230e593c3603581ca9e171d0c34b4f09838e072400e84ef040d02b666480ad199e3bac12b8f0900d6325a784ccc9015a333c0cf82511dd609640e5853d19d13c1e3a0867c8c5b19f431687150ad13c160df8061192d18be31786809e0715540f54501841202b42808cce9e030ad477fc67d0e821a52280c50103d6322c2aa824519cd1406046820f03d102b605685008e53072c27782028d770494169431782d2023410c831703d20b94356464f858a2aca325c35700b214a41b546318c62193a172c7410d1108ce33f87430d3906ce08a8ca6815b02b467185290482339c66c823f191608cc66481b30aaa08241748c9d05ca15ae16f8cd285cb00ec0b48357011a066c17f812503de1a24316864b025e107c1b640ad847e322c1198cc9011a0904673855503363364104850d078202b466982ff0ad607ba056c03f06a60b941738c9d19d605a421180ad06ca18f439886ba8a03067c77e8ce30a020054018805100aa322c64e82df05d6334c6758cd9033a04942dd842302d204bc325862d0d360b5c17c82ff05f63324670827903fd140677e8ce3033e06d417482df05d613a42808c9d19a633ac66c8125084606742dd85cb0e5218b434d82d705f20bfc17d8cc919c209e41004efd833e016429481b49df71cc433a4ef98a1e01040d84ef78aca0274102456b8ad61a243a087149deb066c0308267037d331e3218cbd8e921992070c4410cd21ce437340df81be00740704cb580ba14bc0df425584aa32d4661825b198d095677a8cbd04aa32da77ac26504a63332779c58b09fd3bc626184d10c36127c1f24eef8e763bb639386c89dd732fc6678253199132ce0ec81d119650e6e2628ed887230e6c1c8845a986330c4619845a875f057c01741c18a5e07021d5c3af088e0eaa774c357085614941b64ee78df63b963a286dc9dc712c4213816b0dbf1b7c39c86609dc312b40b584cd1dbf197c3a286fa878b0ecc1e24edd8bf23b6e0f9830e9db30dd41f54ed78bfe187a76acccb1976096c66b4ed38ac2081a768c14d0ea319943a48650861719b4381875086130c2c25183089d9f15542b44ecd82c2061204bc13d02ed024e049809709493b2e0cd826b05fa07aa764c1970359) (q (ReplayFast.packedGroup 6 0x136426d857a80cb002466782510571003e0038ce1001a09e46694009800e33840068cd304f2003466980ab19d616ec0568cb10a2609440cb80b91992002465f8283050207046748c97011e07c434687310cea1a7c38382d7000a003c0d884e5042e14b40f74009817233240068cd3015633ac2dd80ad1962001c6708251032e0bcc16a86a10e461a0c3478065192e0a2467485590a660022032c08f00c201940f840b9801a334c0558ceb0b7602b4658800719c209440cb827b04ee09f464b8cbf19d20bcc030853305aa08cc0e140ab815a32c405580b90a1e14240f7cf2319cd06f626e8197037902ae0038ce104a2003466980ad1962065c26f81c1197e0bcc0f78ce904fa0a246648c97060a01840e1867f0e861a2c0558cd883df0034669800719c207bc13cc2fb19b107be12880ad1962065c0e08cbf09be0034669800719c20bcc2ac8cc904f6325c03081c30cfe1d0c34e84e305a9070613b82831e36332205cc00719c209440068cd3015a32c40cb80b903820bcc65f827705060a046648ce9192e0c14296808f19ca07c434685a90e62339c33a82170ced07060e08ce9050632fc29785a319c90706270800719c209440068cd3015a32c40cb8533197e09dc1408cc9192e0c1404781f10d1a1cc40dec69f05a902e605c8ce7038206f467441c1800e3384128800d19a602b4658819704fa0a0c1448cc9197e325c0f782f300c21a3431781c2837b02e4673800719c209440068cd3015a32c40cb81bd0e861a2c0f78cc904f609dc64b8cbf00c20bcc0e081c283df065c18282171e0506f60038ce104a21c7409740b9837a16a467280b919b1070634086150e621c7c2bd40b9800e33840068cd3015a32c40cb80b90426332413d8277192e32fc03082f303aa07041b681ae8173003466980ad1962001c67082fb04a2065c0d886710e8219f434481eb0b92332465f827b05e60c0c64b4009838600240f84007815a32c405c8cc903de001a05cc391015a32c413c828b199e074465f4007872202b46588197000e1cc434680b9199e074465f8299052e156a003c00d19a602b465881970cea1c1c32d84eb04fe0a1c65f8ce90ab214cc0038ceb0cee1afc6734007832e16ec00381b08cef02b465881970e5913ae32d869f0cea0e440568cb1032e333c0e88cbf05320a5c6748c9709d61a4c35a87190cee3cda396c2ed1df2327233bc00d19a602b465881970e5a33ac2dd81b1000a19da396c0ad1962065c35fc1bd0361196e34f800d19a602b4658819709ba196c64e81250cef0b5c17f8cd88cb702b4658851305da33aa1c8c0ad1962065c1c88cbf04fe0a2c14c8297199e33246748c97041613ac34687310cea06a2215c1970cea1a040d6800103750e4666c865b199202b465882130cb633240568cb103520e443388c970e820a742158ce8800f001c272465b801a334c0568cb104f20a4c6678ce90a663c5433e87410ce206a40d5c21f19b106a60568cb1032e06a40d58031008a01042898ce3193a3ba4675464d8abe025411e82048c7b3c2c33942858136129205cc2871e3602b4658819704a20a140f6808f192d02d605a8015017117261288277015633222dcc5bf08b510ae2ac842a8ab733a464b84eb8ab209b404781ec8723018413381970ab606fc26c84df03560e44275455b832e19f433f87410e8619c434581ab09b613aa2a8c44708923bc227ac5f30c1113ae047826703d910ae13485331e3907a625a8430836702640d941cf89721822055c0ad1962084c0cb81cf03d233a40478289192d019626f81c2801b02b4658806519ce00341168cd8801b02b4658800d008202aa006c0ad19620b8c6758513001a0be40cb81b10cea1cc43578f1687230b94338430780260362121c6f70d7d06ce13d820281570b8464e4065801a0be403281b3046e33241218c8b011a02b4658803d041202aa0d9c00d00ca06940568cb1183206cc183855f19b233841c88203012a02646458c970456167c6748ed704ea18545904391858a01921b6cf070ce106ce0568cb1199206cc0f7c21319b106ce0d980310026332400682f900ca06940568cb1032e16a42cf8ce519d207bc2ac86710e821a240f5825104d20db20f7c0ad196214240cb81b0836701940068cc905f206cc0f78c8a836701940d980b883df02340568cb1007a336410980ab832e167c67483910ab202ac0f74391815a32c42848f2286db071c65f412f8c2a15ea006c065034a02b46588cd9001a08ac109822d1916332467380950abe10aa006c065034a0e44006812f05b90c0e03081c2825f009400b8ca7022a02c2006c391015a32c40cb82e319d6144c1708c9d008206c433a87310e2e19c43a0868919b201940978cbf001a0754181412f80ca069416e801f038e0a0c13f827719d233840e78cc8801b0b8464e8391015a32c40cb82e319d6144c02081b10cea1cc438b86710e8219f4032800d025e0db42978303860633921b6c1a506da081c01282dc86db02b4658819704a209ec782412f99161a240568cb1032e3324046812f03da15542ac8ce70b3e33a2097c36d1991003664582e1193a33640b48391015a32c40cb82e319d6144c02081b10cee1c8c32686750e621c5c33887410d1201942a8800d025e33240f6836d84ca0d24670412f8aa202b465885130abe15a4673400d89ee) (ReplayFast.packedGroup 6 0x1b1e39c86c68d6f15bc3a346638d6e198a0c7c4b7031d1d1e2b684fe8e47164c391472d896e0c021a2c5f3068a1a6a34fc5d504fd19b6398869e831f130c0c7866c8c8b01dc32240cf89920dd420480ce8e57150c2f647238992035c76c4427882e109a390c0a302dd1c7e258871d825606aa38cc55d0861191634e80ff0d8e1ce4322470786e20e32380c6a70c851a2e259868a8dcb148c30346d78cd2172417b46d3826e0522362c07302991afe46580a3164d025e260832f012d1ab6260832b012d13ae1ba84ea8d5702d40518d068c931adc32446a78e921b4a0f5c07300ee259a0a7c1a303d505160a7843702891a8e196868c8d37131c34d46a181460fd407e469d8a8a11b403b837107f20e3234dc5910c3d15ae20c84b90bae15aa349c5610abe16ca327c4650c9d1a3e72b83bf1a591a360dc82f68737101c1cd468b814605aa344c4b1025604dc0d5468389261254186468187c6037a33ec4c30cd919de77287348ceb105c1af84248cdf011c05946658e921a8a32fc371099f1d243728440886317842f184fe8603130c207847709a50ae63a782b38e4e1b5a144cab513a610c415984450892117418088b7051229342608153027a0ae456084cf08ee11cc55c894b157e01d4258812b035605342e186510e9214fc3328ab70642025a144cac303222b04312828915890c060c6866f14990ace1808a4d0cde22dc4a58ac308e20ae456084c3027a054c26084b709a619d456285f30cbe052432887490cca025c0ba831d065602fc159861e8ceb2b0c238813d09820cbc04b8665081e1d2455c865109bb01d40a642b982a613045618469095a189456285f3098e137426686f90e92199404b831d06560ae430f466f827a054c2608ac303262b044a584690c4a2b142f984c70cbe13840a48ab70ca20ce43a4861f0cca164404b832b1565197e0958abf039f175c0e74301958613240c68191116e2b0425d8469095a189456285f3067e187c2bb85910b1e2acc55e83fb0182133437c87490da60c041ed443193a62ad432f8a4d0982054c09e843108ba19bc560847312962afc09584b1029206ac32885c30e92199425b80970a7e0c8455b466f88ba11242228153095a13045618625158a17cc30d861d0b1e0c7455e80970cca1d2437c84cd07e62aea327c12b029110c62188ac1007b130c01e443193a612b4561846902a6130421882cf0c9e22dc19580970cca1d2437c84cd09bb100455d443195861894562813d0cde2adc190894b09ba04a40958abf0832175c218466f86720d4232fc9d3156a197c22e866f158211dc2398ab912962afc09c8417096204ac0a486530e8a1b74213835f157519be2258449158618942718ac48cdb104c26b465f8cbe2b1419f84c90fc21f8c2f9861d0c3e11642f0818504fe12542b785d50c09195619f84c90bfe195430e465f8992197c01e8ac08cbf1894561465b881a0faa32cc56d0bee181231bc4c90c6d119e23384030999195622984590c6f0cdc7664431897210c20f4c41903d117f635b866e8bf7128c30445c98e721a9a2cbc6fd0ab71ce432a4541896e14fe2fc86088a271cc439544eb8b1e0f92271c4c7067e0614251861c89c304e419084dc846712ec0ad84cd0df21d2409b8325046509e613c866489bb11ac25d815b011205da26dc5fd0bf613fa26cc41d0bf61702216c26d1d35033e06783e6885710642184391883210b2181c7030e010c061d98aba85af05b416ac0650ca502263a88148810f021c009808885a717cc25b86088573164455942b39566165c55e4287898e0a1a144c33f050f17cc30e427f8b06162427f42798e921be2119c66502ed06ae2328417035507be35b86aa83d7157c10141c38e921d1a0e0c0e702d506f6051807518f506ee1c781b18dba06b63a286c4835710a40a481a98dba1d14329412f8dba1d14333406f8e0619b2032c7450cbd00f625b84d4801f11ac266400d808a06b2005c07b0cfa1d0431b40098a8214fc22d40078342150403740038012333c0568cb10356000a002c04f016d000e0048ccf015a32c40018ce503be06a433987430d2e094415a400383763364007800d19a602b46588007193a000c00283190d5a1d04344812e800b065c26d84e30009000e0048ccf00ca06ec66c800b197e039412880ad1962065c35087230d1e04bc26d81b10062000c01e83011916332404a80af051e08f4674855319cd04be0058cbf00ca03940078009199e09440568cb1032e07ac664828d192e03a4645804f0083025405840078376003c0038ce104a2003466980ad1962065c02081251df206c467384d909b6137416b86a10e461c842cd812f19d106ee66c800f1e5502e639e80ab8e061962005c009199e02b465881d1001a334c0038ce105e6003c1288197035219c43a0867d0d3606ec00582d280cb003c0048ccf000e3384128800d19a602b4658819700ca325c0558cbf05360a346748cc90ab207ac34587430d2e0ae2055c2f303a20acc34c8731037a10aa032c009199e001c6708251001a334c0568cb1032e019465f82f303a201841598eff037501960078009199e001c6708251001a334c0568cb1015633a41478cc9011e3ca434587430d2e0192002c1b1000a0b5a055c1970c2a0ae434c86950e621d0433a869f0e3602ac0d8800505ae138c270857a8157))) (q (ReplayFast.packedGroup 6 0xd2c32781ab0ca6156c2e180651dca1bf43038427099a1ff41de816b02a629b43e187c51ee11ff65a887fd0ffe3dc64a582869e733ce45af8ed11e493ce625b819114ce20044018ecd166e333c3a88ef09d9b17cc19c8f390a7d070609b815308ca04ac2588ecd08521b6c3718cbd0cc607040ba4f6f8d6a19727b6c5c318253dae09b812b09621cdc0d586510b8632f429f8ef109ea2cf27b4c12b096223640d585f31ecf170c3044f658ea23c9237bc0990ded3d8e28b86069ec3035c1f64f418ac20a3c10149fb93f6064c0c88895137e248c4fa846513f23d044f54f5f8b56134a7a0c72d13de01d425b8f410a8a0a2279bc40b0b2616d2796c49109a527ee4fb89f512463ca44f5813913f23d7c79689bf0c4a27ec2f9833f0c3e163c4f983fb1e8e1bf42ad8f369ebf27ac79489f513ee1e943d18173032a0b3c7a885f31ebe27b47788cbd0df23d1c1f789f107e627cc2c7861b129616ca7afc5f30f4a1e8c19c8f5d850e187c2f0894b04fe3d6e2ea86069eb325cc31289709e6f3cdc0a64f579e8e10047aacb510c4a2d3a7a9c09504053d464fc862513f53d3e33286509e9b0d6c2524f4b818605d27a4c59115713cee1988f3a9e8f12a42664f458b1e0f927a1ccbd0df2119a7a0c5dd199e19440558cbd0e7a3bc42f689ed0b8614fa79fc4a91e063bc279ec32b1e7702f40bd4633864a05e2008c63300213ce6305851f050e1c6430f4f3780e60a2279ac23316353cce039800e9dd702fc77583da9e6302fc07d4f2f817e05d276cc15b1db13cb644a818d137d3cae09c81371196063452f4f299e5225b42358b5a9e53119422f896e949b01cc5264f278bba17b2777ceef0bd93c960a980969e47054c0bb4f21817e332265ac425196a0f2278ec4af078a32d42124f1b8d6a1b2a78bc65d197a1a9c779cef302e93c562fe873e9e2315bc1b54f0d86ea0f92785c15302d9252e2b7894a9e130ecc35a4f05817e05e206ac3710e89034e0c580d301aa00ba781c279099914a62948f0e9bd710042664db59bd6370c0ea8db49df30acc37f4ef788523b9437d84cc9de710f41ec4ef18642056c5604eeb890e05d2774c4b71d953b8e032816a9dc317e430541bb86be12bc0dd84269db30ca43f04ed780a60daa38dc55b0e353b4e22c818499a7101c669438d86e202fc1c6871a9d9b06a4214438d8d8e0e32765c47709a936a62e1842499d70d0c674c5ff0c39339e30e861b063a15dc0bd83db19cb0acc335444188823bb41c64ce382c2062a1c7c38f036306c4212471b8cd21b5438d4ce18862186a669c37507cd333e09c814c99930dc41ec4cbf826e054c0ba43d785720f5a65ac6d10dc132ce239803c996304fc0174ca78d861d3430b4c9d86be36a264bc4b709ad3066764863d0579305e24383d8982b3bec7644c138ace181a39cc5f30c3d1396259812b0e710dce1b984e4958b146c1b541a98352051a561c4b508e6134a559c56104091d5e2c787498be6186a2e9c5d30c351d161d983d68e8712b455f474182620daa02bc05706d51ce61af84270dc618d432747378272193a398c4b1157e1bf4394c55b0c9d1c9e32285b48e4b02d40518c7a8e3712f455946458aba3bca1b2c3f90c890c5e28883648337066c18b4713882e3b8a384c4bb1dc11a8e2ef86a2846711ac11944eb880e13aa32dc4c50cb5119e25d8466801b1454006470383463c2237bc1a30e511aee0eb8cb2833b067435d436183b632d20bcc4c102f106fe0cc81be83db066c0f641f1833607c21a9c35306c10d8e1a9836287b312f41ec4429882e10a2212c417084905f6260817c82eb13040ba417b898205ea30bc4bf0c2d0f7e25e83de87bb12f41ee43d7897a0f5a1edc4bd07b506be0cb81ae8d831c0c36046398e6218e235cc7430d7119ce3a186728da31c9c36846478e4e191a361c7390d851bae39c87368dd31d1437446cd8e8a1b3235ac7490dd518ce35a86328deb1ad43ab46f38d6a1c92378c6b50e250dce37b83728c831bdc320463b8dee18ea377c7410e35139638484e489171bd424546ed8de6122a375c6ef09151ba6378848a88831ba422046e78dda1102361c6e708811b06375844086e71b041b946338d860dca008c63300212b0609e8177898205da55fc46b099b12ec2664723880e1c8a55ec5f30d3519f60c9867c8367068c0d94abb83423c3255cc4c71dad2ade0d18ed286cf0d5c1b345c1883a17020dac19f036907360d081cc83ff068c0ff44d78986135a26ac4c309a9134e26184d2839706840e541c9834207220e3c1a1038d10ce20c8432885f106421743b986b60ee21b4c35706d10dae1ab836a87cf13141f342078346081a100c1a3040108160d182048407068c10143e9898a0fa21f2c4c507c90fae26283ea87db13141f64623898e188a30dc4c70c35187e263861e85bb069416e4189899206220c1c4c9030506162648184830f13240c3461d898e1872310c4c70c4113662f084d88c9b068c3264ab583463bda0c5c4c903152ace0ba848707b1293609c800f88d612ec0a68597001d274e08c80868ba7174c2e7827e929715b421848b78a6e153a307c56f0baa183a36ecc851a5a076c6b046c98d921c9c32b814487171b743a28653028906b61b883c5071606b436646778cee17b23f1c2d702891f86260813702ed1d3e2fb85f509fd) (q (ReplayFast.packedGroup 6 0x28447b4fb5825618ea7d9cd050426340a50ec899014a2872477c0a9014223ba7d8c22f1bf93ebe78181749dbf3b7c0b74fad904a209c13f4fab84fa39ce2b082009c47076c6f84d599ce6388c10b82151ab1388e711821d1a2d39ce7398dfb045e34da747cfab1f5a3a3c1058e229f5b084410b8e0a9f5739cc72e82231bf53ea6015802d08613ce600c801b086127ee30889fb1e713e9e1ed847d88fa1332310cd670bd2358226dc61f0c42178c26d43e38b6e0f8c2d846238396178c29e86229f4b030c0bd4fa38be60a1c30f858308613e8619e8abc9e173c2c37d4f9f86120c340b282029dc7199c05184b31dc53e7623881489f370c347ccc16103293e5e2fc84a4875f17cc30583af0c110eb623a83ac8d271a4c1014f7d84ba371a2e9c32d07ad013e0278053085d0f5e2bc837107660f5c30b43af8be6252c2e9413f827e06240c38141075d031e06380cb005d3db604880dc8c7f101c2c785b4879b063419b835086f70d7c1b884a91ef9057619b81610619022e0b08186807f04e42ee84a9082e11ac25d812b0e6e054c04486510ca6156c1958cbd099e019477286fd02ea05ac2138f47079a018c045803f01d60dec1de80c506a61ae431f413f82ba04fc0c24c15866e061a388c1f304951c2622f84ad0cce32f40328ee50df205ac21383bd099918ee22f84b10802028c26687090df6121c3668ee5078e3db4214407b8a8e01ec31d8710857b0af42878c150d313e563128bd09f27011c0584f918c4a2eea7c7c2e30c0d3e362b9860a9f1707cc1844f898bf20c324b2c13912c932c60a08cb09f0f104c64b4f85819a061a044c12b08ca054c0444f8388c611b44cd4f81896e232a31bc6371da7112c01e49c3827204dc4e1461d8bba176c50c44e3867603340c444d58c3a1354224844b09c5187624a8493067e3b4c19f861c922312fc25e89108cbf12f432f4f7f8b2216c27bec3c51e3a1b3c36385e90711110625e8371088119de231867708511c7625881390e393dee0a987e09ef315cc3034f77896e19f27bac47100ea333a7b9c06f0d5132d6257835f1969022609e808915813dc622584d49ed715cc1274f6996f218945be4e6d9cda17a47334bc197823dac7b48e5f045634d27b5c20b0442087c69c4f69842608546a34bc19782383468a82191bf12f065e08d13044a37f27b3c20b0446087c73e4f638426085c74c4bc1841e083468c4127824e050a53dce9d1aaa08647364a7194e22f04198832714f52f06537832916cd29c67ae8323065e29c253bca77173e2f041938b6e94ef3d745bd832114ed3d76195831f065a2a4a1cfc469073d3d5e2b982489e9318944c64f3f826e02243f04f398bbe262a653c371194d14e609e8139128d0e7e231847113650e4e1cf839308b514de29c853708b53cd64da846b17fd3cae76d874e9e171b341e34edb8a323d8a5a9c57301652cde09c814896530d7c2134b238bb617745dd49fb8bb617744c649738bb617745df44f5817e13d24b2c1371509232e20584d6900708f40a74801866a3b6a27acced192203cc6b943a7895a054c785822502d50d164fd834512da0e9c595819311a61cb45a0807508de064453381371e710e9e5ad83a714ce2d74400880309ea17cc19f8f5c874f2d6c4b68173032a0b3c5ae83a709eb18945af43a7895a17cc400880316960e9c2f0894b0c0e175413f861f0b660ce419e83ef1e6a2cda1d3c5f3050e186c19c833d0b1e2cdc58d8b5304670fcc119434593f612c41a2819109ea24e40a983a712e6258c396896708c212dc26087850f0612c420b813d1e4a177c33386691dca1b0c1b7837112d6102c30787fd0b86232c21247fd8c12181c24f85f516510e9e25b81911272064c43e85f312c625c47b385dd08c604f426084170ffa199c3348ee50dd61b0c212836f06ba232c4b38477081e1cac1d348cb86be25a23fec13d02ee3cf4778831d12c23d244b244f5868a13d44fd4763826e1d8c76c44f58e5a11940c8819309ea232c25b81370ffa170c29f864f0ca232f476c8f25164513d639684b708ca06440c984f51197297c530813909ca298a27ac1371ed207042e18f6b09ea2cc23fec12b0962119421486db197a070479288ca8d3f0cbc1988b12868b0d14794896f12c63d643c187850be625a43fe85e11296181c34f861f067e0d3419c89390b6625941f78f3e99cf09e47a347fd8be60a1c30d833f067a163c49c896112d604f41f983b30186339a1a2cf2913f61ff41a24ef980e605123fec4bf025612c420b87fd100e201459681390bbe1cdc0d586510ca6170c65e84cf00ca1b34792836f14d2181c0c685670ade23545a680a302d605442438155078e2ce41f783f50bf214fc19b830d16aa124416d8b298c8a0f923fec7fd031a2ca409c8625165d2ca6308864f0c4a156c46b86fd1ead1ff60ca80e51e56193c3128651165e29ac65e8f248ec71ca4334434593f63ca409584b1068a201c4028b2d16c22d8c09c85dd0e6e17cc0d586510b861994303856f12960a1c30d831d04fe0bd416884d8868b3dc40c6812b09620d2c3b187fd087a04e459885f3068a187c58985770b1e2c9c594840101823d1c77c83dc8ffb04ac258864f0356156c2e186fd0c0e133420087fc8ec70d2c3b187651e5623640d582870b86252c3034f71832a0394795812b0962) (ReplayFast.packedGroup 6 0xd12010c1a3033e069404685f30c3e00842cd860b0b4612e40cdce8f04920b92010c1a3033e006401381a5011a008410480af0ae900860468b350346067c00c802700420aa40cd828904922d4c123419b833e06840d281df03b237ca010c08d03460694184819f03421afc0108e0b1bf6387470f8df304ca066c40982bf0ff11afe0d181a5061202343f387eb051232a418f86bf0fca0afc7434ca9834a02341658e888d7f068c0d2831f05fa1f9415f8e5c804300640d081a5004201fc35f4b3583460694184819f034238847268ead1d5e39c410982fd04ca1fe43f5881303a20afc7464b038a421494303437b87fa0dea55ecabd03be07640f18ca8957b2af40f081d5196d2af67118cac943b08ac0ea8d2a91df386c1158d54919b27945818ae116162bec4ae853909c90c1e18380b0905b20b473d8e2b04163a5a416c82d041a087c702482d9c2a084c73348258ac23d4a3f6c7ed1c5635841108e968fdb1fb46a7821f1a411fb611582251c291fa62f981ce8d7f1afc0f081d519711afe72681d319a91ace7d1828712963d6a2bac5750d6639bc1158d368d67084c10a8d568aeb37ec70e82191a2d140e2818e29042a357a281c2190426347a199ce791a7e08ac70142838bd22c2a0f6c1ed050634e410b8d18850708747d841ed9ac638b410a8e7c833b067410c822b1c0d06766a182131a45066e70f82fd1bf5024e17e819a811b0a1c2f185f30c3e15d40ce855d06663a8c0468fbd039a0724009801d050602dc5e0408d850e15d42f9861f033a157475181cf05a2023404985f30c3e0b442ba819d0aba16447cf4093840a140c00a80250baa3f02046c5f30c3e164416883090be6187c143819d0aea157475181ed0666023404987ed102a0aac2cf8e391c82084c6f8409385a217cc143819d039e024c7e1894a812717cc30f8287033a15d42ae8ea30666113426385d50c063ce404941ed8be6187c0ce855d011a15d414385e305f21acc7e58503039a07b2359c2f90be6187c0ce855d011a073c2ba82d1050e178c2ea852305e216540e681ed040a184600a802502651656009801f02650cce2f9861f0aea06740e7859f05c906762f9857505a20a1c2f0861f0c16181c34185d506663a142ba85f30c160a1c30f808d0c0e0b4434185d50a060672199c5750be6182c143861f039e023430382d10d06175419985030b2a28740cec19d03d916562ba85f30c160a1c30f81cf011a181c16886830baa0ccc05a8503033a34c4694821b1a590cce28185e10666160c1678f3905d62f0438a8b3486670b3c17241ed9f8e38f417d8e3a833b178c0e481cd0b2a3f2a046c5f3039e15d416882870bc2187c04682f3033a182c30386830baa140c2c18fad060a0bec0f682eb059e37f41728f671cbd07b617d8305016a07b469c819f0d7e23bc3d5843083db02d418282fb1a7239f46fe822f0d7d06762f9861f0b3617cc30f859f011a0bcc143819d03da184414385f30c3e15d4046855d1d460bec199866d83aa076470641ed8be6073c168830d06121a0c0b081a303d91846412882712950cce04682f3050e1f9c3f4894a833b15d42f981cf05ca0a1c30f855d1d46023417982d1033a385474b822b0426353c733864d03460c34341816103db182476687c90b8620b43c486890f5506762ba85f3039e0b94143861f0aba3a8c04682f305a2184412d81ed1c560bec112820d0666348470286b30c9a19b4341819d0c120bb46ce41ed83a22af4563408d8aea0a1c2f9861f011a07b42ae8d3b119a3a8c2cd8eb31d42087c71948cd919a07b269dc5f3039e15d417288cd8be6167c30f41ed8aea17cc30584b9119a0b9416781ec919b0a1c2f9861f0aea0b4430586830c0e175428185e11ad61c544668b35816e009c13f48cd850e17842f9861f003209fa38ac029003602da281c1a30ac23f1410241ed8aea17cc30580b505a21a0c25c808d0c3e07b417285030b4635a2281cfab119a0bfc2d18e8285cb0d141a841ed8aea12e404685f30c3e3acc1a285a306a102362ba82d1050e17842f9861f1c6a3f3c30586070d0617547d58fd1016a35ac59a8eb51cea356c2818555011a1afc767871505ca07b40dc8288966b02d459a8d3b05fe3a163fc87fb04fd2cd646682ff05d60a240ea8dfe919b23344f680a3166935ae7e98fd51d0a08646b54fd5843608c469d4fd39d6a39d410e8d5a9fa30b3c71a4fcf8be6187c2cf8e349f97008401184309c6b15d416885f30c3e0a1c1a88e350aba3a8c7e482890b223e7c7398fcb1cc2383c1098e909f973f2c6ff820d1c493a8e2918f39036938d6305860709720bac1a28ea31f9e38d41138e249f9f087c1118eb49d47383c751822d1d213f3629181b49f97087c10582211cea19346ad45758be615d47c64fc983aa07647074fc785fe0c147274fbb85d6181a2bac5751f530bac7bc457589720b442f9861f050e3eec2ae86030aea3ce47d48fc09f770b441648683050e17842f9861f05963eec1244fc5805210c277bc45f1ded0b2625c80270032067c0d18fc30c06092412682c901613f0e0cf802b00323f0609982f09b6b10046da46bf8d7e27aa7dfc6490e093ef614781c899cf117c6734fbb8b2239cc55b857300520254303827f0a4e093a7dcc0a302013ede2cf83508127167c1048bc1012602da50eca1d0152)))) (q (q (ReplayFast.packedGroup 6 0x11c436241bb88c206ea631c4711e4d31860d08c6a8093012403f4c5f89523bda62dc20b1ec531561cf8f34989704f479e4c4788e2333a172c56105c9023604a808c89d711c47c144e3831a138a0cbc4c709d500360cb800c98871b6c65e87e0893311cc24c44d58322135261fc5f9039d1b4616d84d8879310041e486d10fe1308e23984b50721303e054877098131d6c3dd87b30f6202941ce4abd8946182a35dc7990c1b18943cd4503957a183435d8df703ba3302199c5030665069e0d381ed045a06725bec54f010a151403c8c9e966b066c124480386523c123f5c4ab07e60ecc78587f08da31b4437f4781881a1d1e1ad83591e89183655e8cd11c2a074c72345e1867e00820bbcce702ed0ede19a8350819303241db83e6893312d42174453813215842f04361812a200c19a864c821b114c0868d21051212641a583608933123424b8453021a3484144860905c612643f5830d1669114e086874718c22df4604860d0b360d845768781008e183424c8497069604443f582a700fe114c00e8803061d3026690810d0e8e303c5be4747821a308c604853b039a008c0d08497091a18242e885d50e8e182a611cc23021a3484607c497181e073c1a24c3185b20c32611c10d15da34846118c31181214ec0e68c39802600740594c31808e30fa611c10d0c1a2bb46118c31022601a46ac81cd186714f42da4c31821a302429d81cd00d6169c0904c23821a2bb46908111181214ec53cc1cd0026007405b4a7180a6148478747eb98aa31bc10f8c688b0f16342c384fe821b0b14086469f91fa0c8447a445585c614fa086c499092e1a7c086831d061e114e26384c914e229e462d8f5d064a2e82228c013002a038a086c451098a13241a48c3901be043462344518d3e348424c849708a2114c22a84450fd60d241878c6318de08646258c308fd70d2434f8c631a42131426487eb1632297405f82cf11911fae136826718ee317462f469f9a420d243f581b30abe167c101801d002a02547e6869f18aa31bc61c8c77186608ac6118273038e317a611c59f18ee131458c83cf0b5631ca34fc69f1a421fac2af8203002a3f3404a834f18451a7e69084c70992310c52e869f1641310e6908c431a42131c198832b1661316e26384c914f23d745388a869887131c2648a6d14ba0cb452f4c41812a200a61ec1a503460c421b0cc411886087c61e419983320d8261fc06900fd303e61f8c40981330246074c5389de080a306cc530c1a089c10f8c5a98db068c10284f7005d319e00c80b698a731c4633822318a5312e6258c750c9a318c1098c55189f01447e64c4b843608b46318c55012a081402884e90369183624b848d18da18341168c4a985f1474614c0510369308e6118c3d0456310a612c53b03912bb65758c29185e087c6124aeb95d6313c1128c5295d708841158c6695cf056c3f04ae593b22b9c5728aed15de2bac6f9c0a906f711b41bd4c598a3a307602581b49813302460e81dd18b130260ef8c08989314f40e64c3f987a07440ef8c3f1ab2312205cc0b90bd936d63128a369b3b229445388a38c4a228a635c4f3038a00ba607cc4f181e07846354d6b8a7607326acc53b1aaf01a40e64c0983c6302262ec53d0391312e1758c4e981701ac0e34b7d96fa317460781d3189d2df65be81d103ae30225becc0b03ba312a53cc4c7099229c453c8b7d16e134fe03481c69a7714ec0e54c619a7634fc62581df18c134fe0ec81d118b134ee6278c6b03aa317269bc62513c534c66988a5b06562b8a698c331065a2942694c30b0c2d348624b848d1f1933565698ad70c4a2b5259ac4c709922cd466a8a5106522b8a65bc05d196d1e0626284c90122040c3c04d1780c209cc65b4b7d86422df266ac4c709920c8c1908a5a99730c8c1948a50966b131c2648a53166a2bc265bc533037d29c626384c914e132d631288e89953026455b4b35865e2b62409c153095a05aa3fcc6f90fe3117c7a347eb892e123430547e78de21a123c0c06701b51b7e45f86bf87e622f2331c53d1575188e04c828d040508de01b8ec88367157c11b81b28b4701842d145e1852a080a2d1c52f04ba0adc77f81be8a370cec28d457586e20fdc1ec451b831a3e121bbc58b06ee0f9227cc3f51e61113621486df0d150e762308cb486d710d421e84cd04f205da184cd471c1a08bc74c419b8402081c04a824e815f013428d839d06d5023611c8f12804317cc30f808d00421acc01180af0c16181c25c84b70b22188c2c8801b00520b8c1758683156e066c2d185a5069e0b2c16780b71ab21ffc14488071b6a1d92172c27d040502be05784b900421acc00d84f7005213b42f9861f05ca15cc05b83450b22167c10181b517810b962f98fb70c3d02be01086b3050e00b42f0830905ba1fa426380210d660d6c143844d0be61294304801b09ee00b401484ed011a187c2c8859f0ae6080c1a882e5036a02bc2ba43098be6182401086b309ee17cc30f85910ae60b8c7cf40af815e06340b382e306110afe3f887d50eea213415f886286cb11c4258812b08521b8c31a86630e6e05ac050876885931e043bf87910f1a1d6415fc0bf06c900ae25c8f0e804300840d181a5061213e40cf802b0032009c0468287089a17cc30f84c70b1e0b3c1dc8351031a059c25284b902660bc416486031d1e) (q (ReplayFast.packedGroup 6 0x303619d8ce488f73f1448984b708f6135c45086cf8d9e245c469c34b00411b3e46988f9062a056c4448ed91a2e199a23dcfc51226222423b8901122a11c425b83ef09a2241c23d86cf0d8e232c48788c10a523c4a23dcfc5122611dc2248915096e234c47c847b0816243a23dc3ef111204dc4808471076638d448b85db0652120447282c5118214a40438545088211ec6088c0d044a3c1271ac5f31c6a182a7e2cfc5122e3f1e47c88c1122a23c42ee85e1004222c419e815b0dae23927e2c62512293b7630385f705d62cd238cc625122d13064a5859f0e910b4e0b08edc850f0b4c25b85f90c16147c1438719157112062608371018612041eb4edd86823b7268bc90700ca05ba67ac2b50d3218bc68b46bd84060cd410245cd851a14ec55d44218a221082294c52919ea01e403989008a5314a44cd435387760e0c1a944218846108435e85cc9f17112c7be45018b7614027bec007039a01b422d4ddb866a3e2a6bbc1530dad35c66b88ddb1efa35da6b8cd7104c609cc6de4d719ae6097c6b84fc39bb207446df4d1392921a46312894683db007400a807e833b07b40ce82310436344a2dfc5bd0b7e0bc2320c3a5010d031606286410d213f0628481ae89bb11bc26e4f6d8956100455f406780ce3db2798c6a7197a054c79840b38052006c05945258a4a3b5a7dec01f004a03727dbc4a9095612b45184fb18132081a7d7c15308d212b47d740fd9f7e03f2674c34302c233a455c845908a6062a7d6c09903fd3e9e15c83dc8643056c09e832102f93e7e6d8820b1b9d348e00a80dc86130c246914ce1840233841024f17963a2c7c78b8a5c9f0b158c1024db987de05da6d9c01d03953616030825d037d0c266c28309043e08846b143099b0a354411583089b0b08b411782231a8d348e6918d851a2a08c41844d85844e3612691ce171a4608947164d8f9b72363c2118db29f07177c17b4f718ac608027b1c2c10b0e16c2784c4bd09563c22625c4011e06312a346c5dd0d190f4621c83d10dd12c6628b854e8903122424080e102f910f60bd8179087a10fc243848907be0ae430b4297852e071a58bc471162e3e1c46484b7007a1cb42398b1511962c6c1af8b19095e01d40d680a313d13d7638e8b128acb15941014f1793d21894590815308d200842f9831d039e258458d8eeb82563cfa5f1c31d00422c82594c6a7197a3baa21ac66b1e2e0acc21a83dc8d370cf434d471188be1c4250ec46917c5200e2308b288107040c041444d896211323fcc21f14390f5e1f883d68ba7177c2e9438f88c20e3a272c46509c906b61f881ac88fb0ca40ad80bf07f6200c1b5847c8db30fec7a687f887b702fc36c83da9e9b0fec60b4f4786e23d162ef80970906133a6c2c2291a3133d6460807515ed0b1e67a80f31b09031e16380c702393cf6011802906b203641f34c178d4e32f405f817b02f210f460b4c61826e05ea204c0c718c20a9a064c40901913ce62a6854b09fd3bce20d8f4c8e2312a4212470d858a1c42242c6a7197a12242428ef28d731ae43864eeb817e3bac21e83dc8c67056c319447d8cd632f415986f908fa0f6279ac3fb0956133437c8cbd0d4e3cc26f5c4ab1bd53cc61d980bf1de53c862a18c629e2f19ac65e82b30df23e9a319c0bd0c653c5608b81150b6d3bde1ba8ef69e271514383430b861605f2214c12b08513c2e094856a885710ac21984750c95085e10b8dce8de70d7c42c46858de61a12782c227078d3bfe2eb81e8996f075c65b4ef781a2164c32d4ed180d60732346c13d06561a3236bc13d06561ab40dc86d68db31b642fe81749d9f01e45a14ecd826e3b440ba4eb98a76153a0b7c4b3015205ba757c0a912c53ab60ad88028dc302840b7455194520fc451c40d586be1b8406a404f809e02c2249c5510b1e102c248849307ca186e22b861a81ab0fc406a4ea3882216da747c0bf07663c5c0b746e18dc23a3a750c35f1d1f118c25784248a4314841b34e8d8baa174427f4e898b26102c1f44e878b260fa21dcc56507710f161fa83c49d0b3ae41e08d5e9d070ffc1d98f2083d311cc0f445518b1e102c465855109a539c626083b3017e0fd464f817508721ba43334e6f87661eaa005c19900ba002a726c5f31f191b8615986e08e8b0ecc35386b508721d12702c58f1c09391e00481cc9c7b019c06c452992b201dc444405980b214a271ac59d0c3538ce1d983710ddb1b0c3764e2396060d9a710c09101b130a62af820497af067c0d18246973b2e741948321177d2e765eb832f17392b1678a8ef0872f0e5c562469f8d3e0ca419788ec847f149c11f8c289c3f04dc7974e1d86622db270ac44509492f8e231846d17c5382e2af82009c0b10341f441978b1e065a6fdc6690ab631a26fbc5f30c1535661ff8371193d35562c983ea99c302641534197832e18fc24f83b50a9a3382673c0bd055a03f2672c2c506a133462c785f30c36252c30540c986ea0322667c54307553306009801501b1327e1d980bf02ea33941ec4c779c2e316c7344c759aaa108c67f4c7389d231c6277854e98df31840e647c99d263a742118da68107019c02380828f57105c25786e88f531ee43dd802e87131eac3d4802e836306c41c447c78f8e1f240174c6b8682022a0c4c187031212547b84b29895e2ca22d1c1d90b451c86259872098d3) (ReplayFast.packedGroup 6 0x1d0c45883ef06ee2d5a01fc1bb0512107c0a28f2909ae04ac2208725027200fc5b28b61168a1cc43278651197a199479286a3169e222458f83f30e462d5a01fc4d70376107c794812b08821c9409c8505028a12c420b87c305121f9c2ee86770b86171c303803f111207bc31287311eaa2d1c40783ef07e6316c5ac88d906ea033c24887fc83df04e45b18b43169a12fc406887d06a20cec19b877516721a8c0aa85f10b9207bc245874d07620ecc30b8b550aee101c786487d869216a46f4480d863a0cb41a882c50ee900fe044803f065e2d8a0a2c14509af06ec14484d708911c964068b2c89af00842f0833d1e2e25c44b189390bba35da224cf5912dd051623081bb051204ac03c8441028a04ac3298ee510063d545a644418042178418e83cf111107ae597808914d506ee3e182891966110425b803d1d9611740dd8b2f16ba25c45a28139025601e40a586531dca200c5a741bb8f8612dc765844119660a240dd85450bd22c945a0871d12cd06ee3e184b71d961104659828903762d044b6807916963e1c14380870e4906ee3e184b709ae0fbc7658441051207ac4b18b2503762c9a0f5c5dd082e12dc26b83ef007a11742248ecb05123e1c4658e35016a021c0f58b3f11a22d444b48b49097e04e437341eb90fa233c05181eb18f521f6258835f037621f44f7896a837701e409581ba875f0ebc4b1438f80ee0e3a4f7c0a300ee06b2220c7c313f20a2425b8ecb13de151426b83ef196627d4231841713d61774491813900f2110446589f28f87234c59e87c312de183c1a24b3d9eb21f0e14483451822234c4068f51187e12b46358625167a2d4462d88d9031a1f0c77884e10cd204a42ad856b188e321e03c8b4698d712b41a28b6516762d3c60a87c3031a235c62dc4011499305609c846b1e4a138433481290ab615ac0a68079168930461a58021068a30443078b6298230d141a582890c1e073c61f85d716c21f9c4fb8b2d0bee17d459c847106460554608818d0f863c9479f86690252156c2b58ecf188d30465a6880713ee0a2446a80b500e6028c6438d6d010e17a479c8d68871f12bc1c74be39ea21cb44fb4b3189ba1d4476c4b2380e6056c7664b1d8966239252fc15313ed2036597862516611f9e402862510190f3e0a98f3e875f1a2452f41f189720eba062c4ab0999023e047826d079e03140f844218a5e151c3f38ef48087010c2104b178ce606ba58acdad1b6e086c6d84217962a08b410b4b159ba6084c6f14a5d94ba085247fc3bd01ea23fa589c5e914d9085610a8dad0456373a10ac219042a36c252ec2e91626016458a82191bba36541758a5c962b2c4c02c8dd11b9e0bac6eb851105d20b7c6c88dcd02d2049252ec21914ba379a589c5d7162529b653680a1014a28d2589c2e9097210aa536c90b01522292530c50114c2298e5318a65844a083c6e74a639a1208346824a618a02372c68382191bb129762118287014202945184501841202d2092c42300860494280440588ee10147968f0c93d301d41fc80fa87bb0dc41fc83dc884f04ac213496181521faa272c13709c9245e258842887170e2c214444d8256119422644f981463cc432184f8922b011c0408913803a02c20b5c4b1025605aa487c07108ea0ea2483c19100790f1625980a30789240625c84a491e302f4198817889a712dc26948e582a6028c1fa8e8e919318cc2008f029183033463547298e521982458c3270af217c430b45ff84e2185456b434382c217fc1a1830e915715cc77048a187fa1fc23a0c9390e8226fa444c31314d10a1655a855f050a0812307c5d70972183a3a0c5d709720c4c3a047c391a629b41a284b90bae29ac312874194d2183e77f8c230e5a183c3a043138f8a1f0c535862514da17cc52f81cf14c604e453384e50e62298420083f3115629941678196860b039c0a341a5834a068c18942f39cc63a2c74f8e45060a09941798b668eeb258458e8b1f0ee60d1425a877506022c523bacb130ee6064c46489e9032229740a981371eea194465e8f23012e2f8a3b9cb1f162e258235cc6b91ece316c72f46b99c1a38b41088dfc8b0b005c16e45498366181a1c7c3ff06be0e3a282c56f1eb50d8e2c28f0c806b00d4282838508460d8c35c85488afb097c2be471983223052373c37108e21b9c31a84dc8cab0ce40104287922a11ec4448471050e0c7419a8339066e23944788917164622c409c862512261cb425b8901120e1204487834b11950a1e1438021122d0a1e48a828711821c6447288f10caa30444584655922a11ec0b081850caa112c48b8625007a244a38ccce5050f11ec3ba87730e32244c4508287122d22864448719122606444588137114211ec48a85db11e20cbc79286690dd6156c2e48c4705ea0bdc16886830a7e170c63181db11811c6648a80210e31304634686a900de3c9445048f98d7a0c4223dc91511f23f1c48b847b1f8a244c2ed8c11096e00f439688cb1ef2135c22e89010a52243c2e183ef1dde1c1a608c8f911823f1448985451dd2240247ccfc7122e23e47e28913032222c4194888915ce19a42ad8137122a11c40a6872d0a511b3e20585b28ba7177436b447b9f8a244c23d803d1142064436788b088f73f1448984b711f211dc480847b116206442f084d7122e23c41f785f11196243c48385d311ca))) (q (ReplayFast.packedGroup 6 0x281434d8b1a87a3179c34d8f5c86e72b1c4ea871d15a10bfe17585d70ba2170c23585730492066c2b184ef0ac2182c2f285b10b66123c2538c7307de0e4c55f81350df63ccc77289d508522b4214fcb6d069225f45038ad30c7e1a6c3ba8f790b86175c38e8b8e82e318944bf4131862a00fa02fc61306760cfc02f818f172d017e30983370676063c5bc86ab16da04e41a4818d063a2e542388a0702aa2b4c02f8b8f0972175c0e78659170a181c7bc85f5040212cc01f8145062a02a409482e905c204c40b88bc105fe02dc330801d0ab6071c14f814a80bf2b4c0aa84710be2177c09c881b103a12fc20b812b0962017c7c183730296194432981c3099e1ad430b836f076215dc1e8848b17190dce258812b15a601c403c81db03a6075c5c086770822170c09186071ef2313c01f83151c19017e258812b082e11c425f86a50d52172477286e901561b043a68427122e052c30b85110b8a01e402f83d10aae14c41b946ab8c260cec0c7897c8c27184c0c6833706760cfc1a486ab141225fc5bd8ad50c7e1a6c01f8f790b86175c38e8b908d57132c3128f6913022b5c505863f0d3600fc7bc85c30bae1c745c9469b862a37646d88f9f0e063f0a31fc2eb0c0e3de4627803f1c160c545318dd88c370bac37281b48c270cec19f8b710c4a2dba2f5cf6916f5179e3128a08893b32bc0eb8df485ff06346d8429f83a6077417f4187831a132406688c10a36138c1618187093a057c22584591efa13bc29e82050549061e0c680cd1182146c161829f054e057c55940cf82c217e419b8187061a0c3c06783cc8a83170c2a045e38b86245a27cc3f509f1174e36583c6871704ac258846d0d921c1c2f4838a87b712cc0a984bf07660fd464f8f2f07b610e433386130dd1171e26786db1d41137605f83f906e204dc38d84dc8b0b1d4426e4549814633b21c6c46f00ea0e320d8c46106be0fc41b881b0891710341f2444982721a8a220c4ab189510de25681531e061ab2215c34502450ebe0ba86f9062710dc26643039c82360c1338e5e835b0d7c0d642ff9c72390417f8e3e85130a6462e423382b63cfa0f7c15308ca3baa0f5c46b037704e436240cf85c61522037c1390d463dcc79d403f837607ac067803f05122d842a28b4317c6033c0dd87c300de0a2401f8b6103d60edc59c81ef067629a40ad8b2d16c60c8c2a28b430bd217ac22486891e7e3c2c5ad41ef8f86339403741eb9f4201be06781bb05122d84596877503d629a409e868d06561aa403781ef0b0a297c0be41ef819e06ec5b18289165a2d843ba81eb14d21a34354806f007e15145a18f2517c507ae14481bb019e2cb43ba803f16c215145a185e70a861f0c0f588d5059e10442da85770bc22d8c1968351066e2ce42f886170e9a1724351813912dd07ae2f08289019e06ec01f8b610a8a2d0c5f181bb0512033c3ba82af01ca1f0c0f583490d562d320f5cb2d0eea2d8c1968289037220140f540cf8466033c18141eb83de3702067c7c3181a08cc0dd81eb0e4a29ac09e89f903d608cc5b281bb0e4a3c94334855b0892193c0674303963e27e40dd81eb0e4a08cc5b28289089204e435180cf0d5202ac327423383d606ec312803f051215145a3854304662c841628f550bd2110421587c306063bdc2088ea316b216d42b683f30b1a3a346f6430383d606ec3128302846718940f5803f051215145a385e903761c943e182330607236439282891eaa12ac62d8448846706e41288543059e10442da8c5d1b9236f40ef82eb1b5507ae0dd828903d61fdc7d085e10caa174c78b41eb862617840dd8fa11e2e195401f81eb0bce0a242a28233164a2ccc0ad86d684670c4c01083490bc23e8432a85f303d600fc2a1863f03763c5c01f85e70bd20a240e78fb70466054c18186d7075d08ce4f989ed13e208cc49143138bc226fc189893883d7202401085e1063a07c45ae89f903d625c2220c80f0c4a202a01fc1bb007e110401f89eb091606ec2f08f1709ae195401f87c30512174c3d185c68ba71f143fd880b02b6174a2e3c5e1137e27dc14481b90caa171c24884a713f227b44f884690d1a172433483211896225405d80c31c0a27ca2e3cdf712961d242cd8dc48b0b02ec05e80c311aa2d542c78e050cb6127c30d44d7839231742f18748891700fc0dd8fa108833d444fb41ef8392302c0e384f3002604fa01fc03f03de0c0a215c7e710110c0e0dd828916b62d7459586250bba2d7c2f985e10d36299c6bb8f1683df07bc0dd8302876f0b141db4167805200b40b38ef286071e0c3c281f1089107be01f81bb03de2cac3f4872483df06ec01f87c30512033c5b08b5b187e175c0e78b390c0e17d42f9815516c6203443e8351028a04a423881391f3a3cfc32887410cca0cec3518774828b175c25c856b086610ac788858505e1033e067846b027206ec3e18289028a22240a981ef1e2e1b5c2ee880910162d740f88b6483df0b141a8831d067a1f8479f8b5f0cd204a42ad856b190e05320a2c1bb0a0a033c25681390f860a242f08b5f16ca1f9c40781cf0bba127c251874f1eaa316c46c82cf0a360d44590831d03720bdc35483030e860fbc1f9837716b1033e2568139051218942ef880910162d740e78505187e2d3c24f84a30e9e2cec62d8c1511ae1d0428d8b1f0d461aa42e483030e9a) (q (ReplayFast.packedGroup 6 0x1ddc3de81550f2e0be424c84bd003600a41d984b301460fd4058808102ce11d443a886d0be2105c7b7816a81031ddc3cb801b0046020420a884f00ea322a1b4c01b005202c43bb87bd0932008c0ca80db0a921f5a0bec2cf040e0e243cb82f9093221640b3887502fa1f5c1b48323105d0da60c682f90f2e059c43a85db0be20ecc3de8155097a006c0168369026621b409587ab1b2e1d2c458805e86d30da423a844b109e138c1eb881e82fb0e2410382f90f2e059c43a85db0be21ef425984990766055425e84f7005204dc76c87630652199c334866b0bfa21b40be86e90b920acc3a984750872185c427857707e2175c1ec8f790176081436441678f7a131c2f080210be61f5c18e8167097207bc436438985f21264234838907be13d42bf84c70bc200842f9831d02ce12e42228ae70cd232f42ad86f9018a20a439b8856888b178423487cf088a165c062457f89ea0b3c234862510c2031437c8cbd0cca15fc3ef818d06a220dc18e805f0bba04e417b81b90fe915fe778883689eb0554234878f018a1be465e860d0bc23e843bf87870d5a1e221efc38909320f7c23482bf0bc23e843ae87670ed21dc41f9843687bf0e24256846909320fec26686f9197a18941ef84f50f361784362877e89eb12b423483fb099a1bf42ad86fb1dca1be465e863f0c26111440788710bc63de2222c01b005a00a401185e10faa1cdc3e343df895a11a41fd84cd0df232f417c83df0c7e184c25c8369088a13d42f0880f0ac7175c7bc44f58afe1f7a1efc2f90f36131c25c85e10afd0e2600d802d0052008c1ef85dd07110f7e1ef87a70c4a3e843e043df8f420f7c2f0838a88f70fcc3d943df803600b401480230bce1e7436b8388878b1894429438b8c4a1f02164c62510c10afe312877a840f3ddc1038499097a1a3415f877d0efe1e3c3c6875902aa12cc26a819107661e6c65985f10f2a105c1af83c4857f1a3400d80290162081c24c82bf037a06443ce875d0f9a0bfc34d87d4837b006c011808106ae00b40148cb3026606f43d887a90eb60d7c03a8ca4837b0b2414381bd10990b261ab812b1b3233e41af80a30edd0afe3d987cf10921dc40c8807507f232cc1c58856840f130c17c849902e6081c0c9868d0d36158c2f785f30b8a0afc2f287bb050e213403a84f8857f1ecc430876310ad0a762f282871d062132103c15b02e60be424c801b09ee00b40148ee9196604cc103829d05520b3c1658205057e0b2409b83df02561ec43d98d590eb50f7e67c8a5d007d0a76103801b005a32cc0998ee902e60be424c83570052008c14e80db010213d43ad87590ee21dbc23d835f0256366214ec2071dd2006c0118413010a048a103c01b1dd205cc01487150162104c165801b005213cc276802306a2153c04285b502420a74071417d82e6126425e84f70052008c10380e3103e030c0be86670cd61ba41598439186a30dc12c83de8b8b17143c746c9854606dc7c1882e8d8b3bc43c486130ed11b0631287d68d5739fc735821f1c111aa673c8e65043e380a10bc217007d1a361ab801b06b2008c23b840f0d1911d623a836989f613f427984ed06d11a96379886c8d370d5c2eb8c2286d3175c1b4468d80fe0ea233bc471164519862ed83d6878b3c6c1e2463f82aa12b43a180a1062a3b7a309c15b1c3d069e02f8c44833b00fc0d3819c8bd73c0c79145e782b605543ce4549817e15222f2c3b302b612f425787ab0b2a199c76c877a8b8b0ecc0ad84bd0f2a1d643cd87ab0cce3ab22cac1371ce1158e25b8166818b0fcc06245578bf213240b08ef2893312642fc87910b2a218c2b185c50b86155c43284c31de61edc0b086890fa1155e43384990caa155a2b1c8670932195443484b70ac5171629f84988b2b30fc24c45638c4a219224cc56310ca130c25b849910d2160626a857f8be6059a24cc8670ac621943c88471105612dc016883f003613cc276802306461edc24c83cf0fa206446598ecb0266212c5be87ee8ac7219c2ab882b107e219c2f08fa10fa2206477886690b921a343f745578c4a21a210bc2171629033e0c680ce89bf054c3848f2489330d5c094812b0932218a246c1531dc63c8a245c48d091e14da237c55f0c4503f607e84cc88530c543704427892a2af21b9c5f906e50f462bf84df0b010e36795860a86e71a0c3054369897219641c8835709fd06a609b838c82e302a4050890c82bf045c05a405f82be0cdc19d8ac912ea017c19b833b02be23740b881911dd22dcc03b8cb316ee2dd45b3813906d211840d4880286d304ac4fe415f82e206447c081710322017c19d8349066e0da424a84a302be3e343048773016a07fc1758bc086d305c40c883691da6060a1b4c17103223ba402f833b010e32cc19f83730852109c00a809106d20f42213c42701b910a67de85951a4604ca213ccb300260da4043859501620dcc1e8cca518f6328c64c816913fe28041af8a0486e70a7c294887f08ca236c475889710fe0a1c46f88e11222238c09c85f10bbe055420b84b11c650bfe0aa846f06be028c0958712853f0a7c4a6807515950a7e039807712ed05c61a5833706760cfc2f5805f066e0cec19f84c9053e05c4475898114160d2431f8ad70d3600fc17f8f7882e305c465a834906e63de43038e0b14c200fa1b9c5c30bae0bac17f837307a2) (ReplayFast.packedGroup 6 0x160612486b9007d15fe66581db1d2d034e1a080d28aeb0a447d6456595ae0cbc527454984c60ada2a0c23b007d144628881df03ba306a288cc0703c6315a27ac25b05690f7e2f883de824b05a409244f38a5e3612271c50903aa14bc2a3449984be32da242c48f08863d7a23fc4431c2911ee1068d62843b11ec10e8d350436351a10ec231043a397a23dcd511cd2086474c4477804600a406c447588c219d2234c2790c650e0e22b861907c90afe1c188fe801b003415f8eba888b3594717822f1d8910ee63a8d4a885f11647c5440f88e22cda092c511024906c625781b087f712ac62d43538a1a0d4a1dac465122d0d8e1da836287170d6c1c543f7848a313a1dcc09d07710f7604e856487b31d1c04043c98f0202021e2c4bd0e890eb625583c8872331bc0e3438b9e7a02021b4c4b71f190ae615c83dc86af12b42f542f58612093c01f42d180be0d1a164c05314e20eb4788429b8536198a15fc50f1d91081e110803e827f068c00a8029013204fa0dec50f046d05ce0b9825f04ba33da0b9cd3304c633ba0b3c2951951035606a8dc704b236ea06ac25f04a63752045c463082e12f41b885c6810302040de808b09320bd40b380d50f7a00fc32a82bf0f8211ec10340d582ce0bd404085f90116126427b84f302e6195416782c910b221d440385731f1a109c30384b91002170c4368599103e16cc2bc841101aa213a164c0810932022c0de81670caa0b441f982c885a312b4234865502a6133437c82d10186081c7d7848510c210ec78442d18caa0afc312880e857f19542fc8573084e20041684173837a054c0b380810116126400d80290caa02c40b98469095a13d426686f9057e3cd47a687ff10c20cc42b9870d102d0afe27a86550ef61d9410385730e1a1d9a0b9c01b005202040588655004606f40b980db02ce0bd424c84f709e621643bb8875100e02fc05185730e1a166440f857919ed059e17a8081037a05cc045849906ae0e2c32a816706d221620b3c15308d212b427a84cd0df20afc0b38f351e9a1854430435786ae0e2e32a838b0f790d5e1ab88590caa0b221abc2090e2a054c00d84ed01520d5c2088475073e06d41c883f3018a347c37d8065059e05bc1d4c21f1a990e4600d802d0266082438a886d0f2e0b3c1bdc12b06cb340467f821f19f50d5e1ab83f307e2213a1abc0a902a619541ab84b9143a0d941bd886d0d4a1c4c095879686f702a41bd862510e10d961e2884e86af02a425983b30bf214fc30585c30ace0f1c36686fb06ae213c23480c486af11b41ce80c5039e21b217ac4b70cfa06f40408439007e1cb42fc84b70116126417a87b30a7e11fc305869b0b86159c60442f5887200fc39682f506ae0d9442484dd0f1d0d9605f83b3096611fc79888e50c861b2c78286a086af10e401f844502a212dc29f869b0eb2170c1b2828685eb028460742d18c4a208a040c1bd0116020424c82d110860bd43b687af017e0fec7d7813d104d0bd604082d1108606f404584990f5e1e2c09b835710720fdc17a8fae86af04dc208835707e620f21abc4ad06ae0d64398800f121e210217ac0c3102a18947d0884685a33ddc1d481bd0102126441c876d09ba1e2a0dec081081e0e441688843032212dc765801b0f1600a47c381bd10790b46045839107b21e5c20784c70f7a21b4095882f027205842fc8337061a0b442f088750bb6155c253885908e2126459b871d0ca2194c2e186650d9a0bd4196881f0a361ddc1fa84e287b30f64207439188ee103a177c39105de10ba27ac3fb07e61dc2271c4990766028c60983c6898f12e42ab44778116189404084770bc2211a23bc08b0c4a17843e0879b019e155c430877b09723ed4438440f8116103c04087cb0d8219543ef440f81021f2c04584990a821cb43e6846d0d361f3c39687cd07e21e742fc84b70faa0d7c78e8f8d01521f121d4c47706ae006c1ac80231dd2103c1d4819300fd11fe1fa83f10edd1116261835b083612dc7cb443d82a605e221cc4b711550f7e19785df1a523c921ecc4b70aad0e26382864901f5081e0618579066210d421e408b893221741d982070102211427980230f320e2443983f30f7e1d0c37c8cbd0d4e0f7c1ec882108721f6c41981cb088a02ec19b808a888b15d442884111b8606e43f94439826e054c7a543d98f7e23041ec43df8f3212640408845040e0e2443987bf031a0f663ed883310ba0fcc3a186f9197a3c9432a887687131efc42e838907e20f621c4c17d08260e241ecc72d10a10e263cc8357003600b44378133025632720dec0b10379081e103802300520e2406d8081108a0ebe0c886368713126404088450ef2081c1d787990f7e0e243ed813702a605d433582b30ef21a3442e8e8310a10ebe05d80bf0fb60e260b08718853b11fc267420790661de43cc887309320fec3df84ad07b1059e256815307f602fc21a8b29075d0206040849907121e640b388770be23b643358cbd05661be410388730d3612dc396867d053a2172103c46b018a21720b3c79905f2059c42e820710e50e2604087db01021e64419808109321efc2f08877071206440c688730ef212b41fd83d9949a1fca1c4c5df0272303441088b10e9a172435187f2840f11ac06286f9197a3bc4419417d832632ca0b3c4b709861602040c207071221641c4820702fa))))) (q (q (q (ReplayFast.packedGroup 6 0x15b40f482cf0d460d441a2816d07521c3617582df0e0f1a0c30443a9874e02a432786f317760cac5c987071abe0ea468f470787e60ff45fc8ef717cd1bce312832f1771193e6ad8d49043e346a1d3cbf30c4a2fd20b6c153026e17e4256812b0d12193c38685c30ca61824032868302da0e9c17082df0456366a351c08b025e15b4167832d8d7a02641a5811e825f022c0d182cf025e1d443798ee10c0e12441e4860707de184c18e837306a20b9c08b832c879316cc2b084530d460f22379c6070ea204bc04582cf0a0a174421f85b30b620fbc2088613063a0d441e687270a9d10fe0d181091ce50f361a882eb065b0c241a2412f8ea2181c167812f09d213bc2b085b30b6210442a7412f811607a4097832d059e0f3438c432d884e07a4100851b0e3104be16785c30256317c1f785b70a86068c1da8ee50e6a11ac38e871f087e0f242f688328117068c16785730c0e170c09783cd0872195477081f903e6129c25c832d08ca022c38386f30e3a1c62379c5730c0e170c16786890de61894197861307de1ca44378e8c8de7054c1678b9306561ab437986691d461bac7908c028e0f181c2e1870717761a2454347078e0e189454247078c0e170c34486251771022e04586db9432189450b408b8ae6181c23289c30b860b3c36d8a45146e1f047468a4b0e521774208840d145e022c51f46db8ae618944e786070c4a270c16786db0e521efc74646db865e18942ef846b09760fbc20684cd0df232f40e1809718c2120c24484cf0c2e0f5451e446588ca1a6e49a86918c4a24ca232c74b08ca172638d89b688cb0b3c22f8465130225243cd843707de0f22232c2cf0d22189409e8153065e05dc1f787290f323a32196c5c3059e1a6c1968797131226cc4988945134a3c943338ee508ea267420883c8865b170c1968aa915061c744e6432d8b860b3c09b85c9142a1ef45038a4114660cb42ef84651d1a1ca4208840d1456120451d45c9826e1b6c33386691dca17241da8b8f176e112458446db82a6025c70e8f228d372efc5cb8aaf180226ec52481530656310c1da43c98e523a32168cb0914b2278c0f7895a84ff12bc23a412f834609fc2b98427059e04bc28d818d06a20b44303870305d63dac0cd85610b66041c6b8412f859e068c13f812f063a0f241a8468d821216ca1e4c5730c0e0b3c28285d105d63dac04a81170ea616ca13fc5730c0e0b3c7d083c90a0a1744175827f0d362cd2097c5730c0e170c16785630e8614142e882eb1ed602543a985b30b620fbc2098411081a150c1cf8707025e1b6c4b9868d15522b142f647079f6e133437d86fd1dca1bac3a28f270e0d1d167db84cd0dfa1bac37c8cbd0e8a1d1c62f47438ac615cc30385c3059e14142e882eb1ed602543a985b30b620fbc208840d0a86104c3a147538346042455b47518bae181a3a6c62515251d2e7a4898a8e8f3bc46898c630256273a36dc7470db626b40d889a48db71b6c21e4747933a28ac0448a968e8b3edc26686f9197a3bc438c47438e8a1d1c3a18bb71f222ee23a3ca0f14fe2eac30989848e8706c43a14745941a2e8c4c1861314f91d0e5d88bb50c4a2eca3a0ce0b1ee2182a394c5b30a6a16da393c1171e2a14d42d945cf897217d42e786088e4b37bc6f8820d1be9023e0478e3b04163902047c21f042638e2030cd7b1bf238647098df100c215640474723843e084c7358cc31c7239840e985fe8d57082c73a86ab1c7633140eb85fe8c8b1a8c206864507d11a8e1ac86a301011c6e31289b48e332ab43128aaa80b7045c08c841100b5043e4e7862513a104262c980810b0d032e2da810f054d00be2b682cf0b360a9c084810501a2032c040802f1e72016e711805a8e27054c09b870d8e5205aa382c02718cd1b6e1da86db197a3dec5528a9d03622a5a097cbfb025e2ffc0d88be8887b28843828a40818725244d489811362030c0628279087904be4d38bf3146a04bc54f470797a6288c1da8996825f0ed40978f7a8e0b28ec4e68a4902b63b642f8866714661bfe25e8e6e8de72f9c5568bf507fa184a374c40d0e4d1aee35d87968dcb29ec3728d67041e3a02372c225041a3512370c6e103b2075c64646e198fe078c697447b990634ac0ed8d4e845304740b385b2843b127c1bb874e842308741088229041e11ea114c2111cfa08946a14211844e08a41088d388d93097471d46c588322402360c09902ce30a434d82048d4b104404246a3881a0f9a350c047016d1a6e2d985b1082231ca0ffc0871b2632840958528830707fc7d6809b030510ce25c84328d1b2f547ca8bd28ceb18546a946639486189452046498c4a281a31fc625144118de31288fc87470e8c2694619855203e407682c68c2704dc23583568c1b058418745fd95a629641988b108bd729641958ade8acb34c42b28ac68bcf25541af89588bcb0b6c2e04435818610d2185c3e507ce15dc05d830b0c2d178e09e835687130e243f843138c86191c65e86ff062605d20b2c20307ba08040b284a483d33e8432a820080af308c02b81e88a5b14bc2968e4881bb026406e446988d203c407c8c9088d332840778d72806714240f08ec88017076c134803300150e7e62a839f08be11944dc446788d2119a2e3c35901020f2423b858f07d9119e25684668b8b099c1368e58848f091c2cbcbc1007d) (q (ReplayFast.packedGroup 6 0x182c614809b011a00740128029002a068c16780c70c1615bc0da808501921adc20e85cf065a1292064c58d0a9616d2062c08b034617e42fa85f71ee23e1400e8015004a00a404a80c50192169c79c8085018d0326062808d0116068c2fc8f85013217d424f856f0c8a10fc01486b70c02159c2518f710a360074012814305ba00542fb85f3092e126c0078005059e16d41f7834b095a338400481b508ba0bc426681290df21bec65e80650d9a0324409810f023f3bc47928998821f3abc4c240c982da24e2062c08b0bf23e1404a85f70be60014167852706123d62053c2cf023e1a9408d400f800a0b3c49580a70bee15b42b0800f0b6210442068543125224b4303860b0b8612e40d8892e814f001404581e90d35025e0af80950023080c1db8204801f022c16785b308a60ea408f8121012a1a82002c08b000a129c2b681e9001e36d451a400f81160014097818d094e003c04b85c30ada07a42b389c308d6068c16784ab018a0d1408780110f82291405384cd0df21bec37e8cbd0d9a156c7788a250bf214fc24880c9147e10341bb80630d6e115c2f240c987660f0c2118148814f0ff41f98a2f019228fa008c56708d60b3c19785df0c4a290c00883fd07e628b40648a3c80c70f9c1f24011882e12ac25d84cd02ee1be437d84870912055c0ac8cbd0386133c36683c702f6185c1b783550786029c05d80630aee14c41ea835f0cb61ed4008410f83d2043a062c08b000a04bc0c684a7001e025c2e1856d03d215bc0d184b90b9e14fc55a8c29013219140a28129021e03142708a24818b11ac1978625144628f457382790189025e2b681e90db5003e04584a70ada07a400286db0116129c2b681e90ace04bc002818d138611ac16780970c3a36d42558625053a10440648a3f07e603141d9800f0df61bf403886cd0dd60f0c631835d199d032620880c91dee1a4a14ec625053a0ff4517429d88d612ec2558625099a003c51786f90df61bf436686eb18c60e141bf829d0785025e04584a70ada07a42b3812f000a06344e1846b09761c442a18435139e28b451a8a4b09560ff42ef84cd0df21bec65e86cd012e120c24384cf06fa0f0a379ceab1d82087c71b43e788a6164c1ee83e6886b15b40f481a3059e10442da8453059e10442da8577146a15bc2b389f9139e292c3df832f0e321ba40848a3d0de628241f984348e3317d42e78a430ba218242488cd30e311c4604584a70ada15bc2b3800503460b3c3888743146a27e43df874514861cc42fa85d10c1212443a3859b1e1a1c6651e87eb07e61c623a3c5b51d8e114c1f98cd314791cc63df89f90ace3ce43748a3d0fd60fcc39847458346173c61f8f39087e16d23a1c7110116129c2b681e9025e06340028743146a022c253812f000a06344e1874507fa28b23a2c4ab0ada15bc23582cf147a133437c86fb197a3b9426281e90346273c5168a4b0f7e3bc423a832f043a288c521817b083212e42e780bb02ca0cd43514743938611ac25d8a35018a1be465e89cf145a3d1c52547319d52089475e47199d5608947604711800a28d42358005025e129c208840d147a022c2b681e9031a270c25d80c50df232f438c8a2d06e21c4461f89cf1de2288a388ccbd13963d1452244a7825e0014235808b059e181c2e183a907de10442068117007e0c2436985b10a86149c2fb860b094e12e426686fb0dfa3b94375871318c6290c3888a3506be289c38cc1b114591c4e5078a0d142206c450946f3939e28247d28a3c8a4f181c29381b5002a175c35e83cc8da7181c17385d10c0e149c21f84e986960dca1d4c6070116068c16785b30b6e1ca42b084531db60dec08e8c5906120d143d285cf09fd0dee2b081a30e2a3a32097c08b059e0d44046812f0b66114c1498825023d04be1678351082204bc04a86bd06c313a427785610a9e16c2097c607059e00fc1758308811b0b3c1a8808b0ada0d8435e8099023e10440464005811604bc2b681e90ade12b40d182cf000a382c3268c29003a005401280290136026428d81430da6047c08e834b00e21a8c2e78133068a02140da85bf06f6116c09b815307521fb438f812b0e2617a43f180a9062a2f2a369c08b025e00146148015003a1044042812f0b4e167420683ef011600147058c290136146c04c80150c9a15b40f4856f059e046c1a58ce1036a30a400e81cd09e200fc614802505ba043423584ad099a1bf42ad86fb0d9a0194326856702da04dc30986d30e6204a417881450c02180c1d386f3050a02a45868511184d05b6256816d01520f1c24383b302de0c54545445b98b23ce41d28395083a173c22d832d95da0d12002c12f0ade15b400284110b3a169c2068081187e0fbc06785f9011607a40d182cf011a0d443838119022e1c64309832d0406032c386805b0e360e440e284fe8e1b17e4386439187223c7c618432d803a00540fe81b50aca071c281408d8d7a0d841a5801d002a0264042811a800b30fc067808b025e15b40f482cf011a001419687198bf20d441a287070e1a0dee0b6871901520dea383c5f905da0b84383416d953e18945504005825e15b42b7808b03460b3c002408d825e15b42b7808b03460b3c0b680058e2a31041b08095011a0edc00281050d461c6e2fc82db0ba216fc2e046a389fe0424153853b0b6905b62fc808b025e) (ReplayFast.packedGroup 6 0x14140cf800501ca0bac16f84330dca00d412882a10696017c03080c70a5a002a030c39f016e233453286e0806b0b3c2da841308660e7c00286e508220394030852b001602dc01a86e1055628240548b86806b2b54466818d01a9002e37280c7019600d4005843b0505018600282cf0dca10cc2da840d0822104c2d880e50e9e1adc30485c109b2125422c831100c206340c2805f01aa031c29680cb006a079c5728ae8806b330c7318da31cda00d2065c0c708f6002c66181db1c71002e00582191d25031e7338d4f00163a9a05bc5e9016e083c1128e7a816f18841068d4080c3038c03080b70dc205cc66a40b7868e083c1128e751cf617a453b4061868e0bcc030800b1cbe368c0928e5c801708646658e9b1c823a5c1c2800a80c311ec2b28d48805f00141678edb005e01840cf8c59018e063401f8c2f0696047410881b5016e166c1758013002a006c15080e3043a182424883771e1a153a064cc851aca126469640c798b230bc0914061800a0b3c0308596816f14ec76840978d52083470940859cf2082c74a4061859e001401f80850b360184046818d020a0444469834b054a309404b86ab1c823a4466581d30ac9025e7068df5195e031c7124061805e02142cd803f000a0b3c07280b7012e0634082811111a60d2c1528c250e4a01841068dff1956031e0eb856480c337e470782fd00c1025e042859b007e02dc1678005012d02de16780050426087c6e581050222234c1a582a5184a1c8a04bcdaf041a36b2046cdb11b9e082c6ec408b86b20d6c1f28080810b00141678084805f001416785a7005e30bc042c03f00b71ae402d8085041a089c70340859c2e086c6fc405b8d723d9c1168c76805f0b3c2d38005001f084401f4005859e022c002812f0c0e003c77084b9068a00bc18482e709d1003e097800501160b3c04b8345001e3c542d886d30611003e007802f800a04bc303808b059e057c393837b0b65003e0978edb0116025c1a28005059e0c2462c8229082231c42934005811615b40f4856f000a0b3c00782011882080c2fc80cf003a0054012809b011a064c1a5830d05c6182425c83450266071c0da805b005e1fb42d3808b0ada003c10180150ade08042fc8025013602341a5830d05c6182425c81b5068a3104167800503d2033c0c98133003a071c02d802f0fda026405b81a3023a021416d8f3880b72b4c2f582d0805f016c3fc802f19f608946cd405b8cda34b472082211be900be3fc802f1a2a0764688402f82d208945038a49139a0cc4707400f8ada15bc04580b703460b3c046834b001e17e461f81fd0e0e1c3438d810900b61a8c2da8623005e030e16c8f1880b7068c04580b70e361adc0fe8c3f0bf202340c68193000a0b3c20881190b4e016c0618503038a0e42007c08d031a064c045856d03d215bc00282cf012e1934614839f068a007400a8025028606d4086800f018e10442ce81190b4e030c23c80cb1c8e14446268c650456309a063c2cf0c9a022c0468097068a15bc6148015036a0094099818d003a050c3608ab5032615b40f480b7000a068c08e8e870d4602142e885bf08b616d42bb80c7132a24c44d289b9062a02a431040c7887a04ac5db8aa918020f7c5e840c3961229644f1895b1602139457c40b786b20d6c040840d00c5029e04a864d1f0a182a04bc4b901161d047d085cf02fa106400281a3059e14142eb81cf087e181c32c849709463e14046864d028a146c00e8029069604a417481270e9e3384004845d001f003c5ce8a83151e0c8c557400f812e003c7488d5b040e389204bc99514420f3c547400f826224c411989cc800b031c30380b70922022c0d182cf0792025c32a80cf099602dc25c80c7073e181c007800501160b3c208840d014e045c1e6831d066a030c31280c8814f104404b80c7059e0edc1b08655019e031c30380b7097200140d18464812f132c05b84b9018e0e7c30385d10a0a170c007800501160b3c21f85b10b660fbc208810f06a215d46398011012e007400a80a6821f12b40c68345099a1be437d8cbd00ca3b940878155062a05bc4a08ef11309043e4c8899308ea263a063c0b70972003c002808b059e15bc2b6808d0c0607a40638c29002a009409981b51852009400e864d1c160d142b382f106960b7427881cd19c2166c2ce85930fda047c31285e9135226c41f986f2818f022c05b84b9011a0d142b681e90ade159c248800f000a132c0d182cf06961a0c16d86bb0d6e031c374811f0c4a26dc4d489611361031e26586bb0ace169c79c8377023e18944db89a9136237cc4d040c588f2122a05bc0c50116182c0638c41012a193408780b6818f0314305808d031a022c2b681e90ade159c304800f000a132c0d180c707ba080410180990ba230fc3228345073e047c312898d1302252419580c2823f269c4da8961135d03264fd898b128e269c29c897f133e12044d740c7818a031c064810f8c160234304808b0036005c19a81fd0ada15bc0d182cf0ba230fc38382eb0212016c35185b50c4600ba064c0c7066a07f404580c50c1615b40f4856f0c12001426581a3059e1aec2e88e8d05c6042418681630811031e062860b011a0634045856d03d2159c304800f000a031c1f7840d095a132c2eb8345073e133437c86fb197a0194366816d023e1d2a063c08b156a))) (q (ReplayFast.packedGroup 6 0xfc3868b09056219d4327406f80f619546008005050e2aa40ca83b7171e2edc0378b08824b02d411e8f8e8243127c250830c82270c546af407b80aa0e7c087807b17a22f4c3128bd5000a17847d0828717362a342208b76821f0e7c02a8a410cc629142f08fa1000a284c4e58a0508820a1a03dc07b00aa12cc1cf810f0b9200142f08fa1050e250c464897a821f01542598005050e10047b686fd0ab6043c063862517762934586410f80aa0a1c20085e100420c743098a5707f62a0203dc39f17fe2edc2ee89b302aa0154002828702263004191807b021e2e3c08fcb09023706ec7a78448821f177409c815506760b146068b090376043c3288635062a199439f803f05ee3de42e182eb1f9217b203dc28713662aa403d80731611044e2f08fa115522e3c36b8b08821f0634143872105aa06ea071c0bb0182017c0c440d582b617c4194830a819f22c42bc80c10571032e19183291501031e5dc81eb161502de0aa8428812f0b2c1a840939e8623c2047c3ed010102162278ce280b733a41a1405580aa016c1d38bf080c30b147bf405b80b62a6c00282870e5a2f6c4d1806100aa2fd44d1805b15360014143872d17b628c409b840b09a6111c2c28153197e23c405d8d55170501ee7b28c4680c313745f5405b97e61cb45ed818f050e01545fa85db096e06441d78c9711962f241f78beb06e230345c188b10af203047d340558bc22a6c32a8bc902b62fcc5d485dd1f422e0c36b8afe808b179c4a9402f8c960bba005c5f90a7e12541884007800e002c10f82211acd002e4778e9c800f38c470d82251a4d00161678007000a3ea47ab40078016001c028861a800f0b3c0228007005e002c02d80610b6a0154063850280c30b3c08b8dae80b700141678045000e37e4017800b007e016c2b78567105a027c0308cad00f60fbc2098411081a167408b81071dae0d446bd8e11063a141c1c28421019d01ee1678007008a00bc005803f00c232b40028df91c1a016c2b78567105a027c2da80b7012e01ec0c981050e2a1c146bd8085011e164c2c385cf14e20eac5798af915ea1fac57b408f95a62b3456583f307562b3c1ba82c8810b09441338c5d0e4901ee1678dae80c30b3c02ac1111b5d001e022802f059e0014005803f105a039402a80070222044c08183510b6a35e4144872503b2097403d400780aa0b3c002802f001600fc416804501ca32ac003806104ba35e40828dac80c3078c0424007805e0b3c002800b007e20b402a80451956078c02d856f00c21c94003808f0b6a0b241448c5d075600840c380931bfd023e2b3809f059e0fbc2098411081a167408b8351063a033a02ac2cf000a00bc005803f105a016c2b7804500c203941068055195e078c04787250196045c6d840cb800e0b3c2da828918ba0b2401081871c4a0eac049cafd01262b6a047c1e304a60216397819880ab0b3c41680e50222044c08183510b6a01546be82890e4a19b403dc72f09e501861bc8ed700c208347138381070a38a40898cae80c338041c083850d52044c6554045800a0b3c017800b007e016c2b7882d00c2087c105804506f23b5c73b8381070a1aa40898cc4808b00bc005803f00c2082c10f82cf000a20b402d8045082216d403d808f000e0a241a8811105920eaa03dc1df0a120394271870b1e0e13cc6c08103198a00dc03d4045805e0b3c002800b007e20b403081df0416087c284805b0ade039476b8e77008a02142da80cb011e01ec2718cc50e16040c78384f31b01032e56d828918ba00840c38e7515fa024e1978a54810b045c6e74061805e0b3c002800b007e20b4284805b0ade159c04f80e501260214030803701960fbc2098411081a167408b8ed706a20c7406a838500f6033a06ace930426398a067caf915ea254c5798adb076612ac09c83c70d96199417b8f830bb21d2457e40cb859e0014017800b007e02140308037105a024c284805b0ade03942da80b700f6023c063c53d14f102de1bc8387070a3b5c752407b80ba14bc03d4085800a0b3c416809300b615bc088811302060d442da8289011e372c28482131b060214210837907023b5c7494093859e07540f0808f00c204440898d3f06a20a642da40619996084c66140559afa383412b8dfc80170014167800b0b2d010e73f82631b01002e167802f1dfa14140da8013002a006c02580550016010c17586070866167421540438a0a067c167800501ca08442b6859d0756048c08e8193031a0a6c030874f1d1a073c3728043016e0e7c46686e10556083c11280c71cf614bc71d40438dca0eac1a580cb0126010c7338d4f04323a5a049c2551906333464d8cc30126332a065ce931a9608647314043870a17a40218afb03b6367a030c58d0b16038a005c505036a015402580131dfa0b3c017800501ca16d42098411001607340e3852b04a2018406380cb19fe352c64180cf1a9d032e7d08005059e032c10c8ccb1b4e3a4c74b80cf870a010c17586e4808717a402140cb9cbe330c7318da31cce0e140b48a2f1456189451640c78196083c1128e7b198a031c73b40cb819608346a08c81018e34f2065cc851aba3584063c3850a0e078c2a3870f057501861758433068a0d4414b811a801700bc28281b500aa012c00d801500263bf4005803e806b2b443f58acc80170b3c2da84110826) (q (ReplayFast.packedGroup 6 0xbd212ec1111b6107760ee8caf03c638aa0eec1df03ba336a119c49d03ba074465d42238222376210eccaf044633720dec28b1849023e1ac808e820f0de41c285251d2500361048261020e06f46c68e2f04ba08cc01b863d001906f624c867f1e0e19cc34a81bd043a35f2130cec51c5a126401b836d0019041e10481071c4e38bc28685530c5a1262083c2090b0200dc00686710ce63c1c34b849909ea3adc0838de484ab37d472082231cad08f67208df51cae39646bf81bd0c7a0872119c0ed056d08a610485810b9a39046fa8e571cb206f4339869704c2393c6df81078522041c04a8181060d089e70585f902c906fe11a8f52800306fc0008ec8831312643428188843b03b42a4421b8a46090460e42139126248403a89da8423237c03c88b88417222c03b899c840f224c49089df09ba276a0ffc0bd017e280a0f9c0a5146d07ae4a0894306be24fa0f3ccf91a16108c68741db844236c2098cde3026236c206ec1f301b9073e19d819106a107366f282691b9d071666580e71b0506a60df86850af50516050814480ab12c402a41a7896e39320d2c6eb0e55063e25588c8831314cc2be40ff8bf203fa0c3c33b030d0616227842e828f0d640a34033806e00ca01cc03906a5060e029839682fb101c1b1417b8b12160c2c7808109fd05de1fc81a8809f12d4239824f0492025402741739962034a0a3c4ed09f6051a0b7c4c10b560f620b6c35906b6023a0b4c74f06d1058e147859880ab12cc02a40d382c20d040d280d282bf12542fd4159880e0d8c1bb8e8c82af02846a3414995e22f145e6838f11f9051e084835b1ec202020a2c0a9121104c61178d08825f051c07a816a81c3177c25f8f25027a0382093c5d10da104967bc803e823f080c00a81b4822736546ee84231bcd043e6c1842d1cbd03061fa80c081ff109c61e40e386b6171a066c19b0b01032e67380bd062501ee020824880df01bc06583af00f601bc06581911dd228a426a8a4500aa287c2f880cd140a0c9c7c08a430cc228e2066c07b00de032c0c88ee91452015419d8131031228e42a880bb019a0ecc4f0828719921b54363869d1485032e03d892f00de01544e581370e5a0014514828707fe038c50f8655087229144fa80a50196281479d8cc719cd038e03d89cb000a0a1c02a806f0e5a28a41ff892f00ea1ee43dd80cb140a18cc05e866b0566191c74180fb01fe28e404f80a50552102c4fa83690ae63dac318821c819701ec4e58005050e0154037872d14520ffc497807509ba044c51c407b80de01ec02a80cb0bf212dc21c80050c1602d407185ab069e325a071c439007e02a4002872d050e14a40438c83055a0ac456840d58ae215342db40cb80de01ec02a82c5000a0a1c05185f9096e1cb421c803f0c1202d429480871906321410f82eb18f9031e00989128183028c25983b31e62174a05bc64301f5025e09083e480f701bc02a84b700f6064464b8ecb07de063c46582870146025c4c98bc3179e01d41d980d501822dda04bc05500de01ec0c78287014612dc0c888cb1d96135405b899b136e26d44d585f10bb6025c063897a812f01bc0c78287096e0644765833b058a025c01f80b512b214a404382b1190502de0aa805500de01ec0c78287014612dc0c888cb1d96135425980cb17c22f9c2f8811f0cba02dc345803f0252303416581ff16fe0abc57b40cb80de063c14384b70322232c64b83ef120e112c76584d500aa01d406a810f0be2038c5c580cb06d215cc1658edc81c7064408f864301c627a2087cbf907662e4c060c0c113d21c0466440d58676025c05a808718f5032e01f80b50306079c682407b80de01543968005050e028c03d87930f2a264c4a1899b07fe04bc4d5840b021d01ee02a8005050e028c037872d00f6032c06a8a8d179e2f0c24983ff00ea2f540898b77017a04cc47841138816134c1628f370c82000a06ac0cb00aa001414380a300de1cb406a87d30faa2a8c54a840b07fe043e08783690ae60b2c10e8edb0b6d043e01f80b50225035603780050196043c09b82870e5a12dc02a84b3024e2f845f38be508163b642ed84d30cce111c03280d5016e127c092412780de0014065810f026e0a1c02a80a30e5a0ffc03a8145166201bc2658bf90c522e4c20587550dde049a0a2c633017a04ce335864701f5049e128859300060f4448a8d6e821f0a1c02a80a3096e17cc7d084931f1a2e2c06f803f016a02f418a8cf281970014037872d00aa032c0978a8c81970154002828700de1cb403d8127152a04cc5568aab0be2176c06580c714e5032e2ed85f100ea0fd41d984b304a2032c5408139188e194432986570cca1a9c08780651dda191c17b8cc9016e1a7467a8fb882670a1c3968a9500aa12f41e580a3096e17cc7d08f8d1502037c5398aab016a04e42ee80c1183e1b9a098c1910676035c0c4412f850e14a427c4127896e12cc2ca8b1d0bde0c54092cf8d007d047e25f81910766043c35a86150af2069a087c3f50789031e19383d680f7054c0aa8a8c80df043c03789b300f619542e4406f80f6015432a8005050e01bc7b686fd0ab6047c31280c6823f2eec1fd8b0c80df00141438055014601ec2fc806f02c20cdc186830f024a2edc32a8c01000a0a1c1cf811f171e05842fc8337061a0b6c2828655180221ac16982c50212) (ReplayFast.packedGroup 6 0x364041833f09b5020e087800104820fdc162821b0b5616a477e83ab007e020c108804105320284642419b8002043c1fb85ab0436067c1368031058a05bc02041999c76097c73f408d8ae6023401f4185867a0a82087c005021d060e4a58748821f043c08ac5730001043e087811482cf0d2c530410f859e043a08cc34f022d043e165803f058a00042d5810f01062b4c45c8217066610045664117842a3422087c0010ae600140878115816a091a087c5a90469041e7208e5f04d23a6a076c00101d315cc05a40cd83be39043368e9680c307541198e408087010c087405383ba383466581e11d2d00060028fbb0002014c06682f50b020a3c03040539f7603342d985b100020bd42c08053022e06f41a84053819a16c400082f500a603342d880010b0217340b682f50b6614ec0d08607016a3b6c1c68d2103ea13fc247854f030a16f41c9403180620a7a066c2cb0199037629e8db31e81033600080cd04ee09ca066c23f059e085a030c53d018e072a029c0c71a75010647488e70c4a23aa01dc0e9038900e67cd8350806709646ec40318062357c0738d86806303d40778cf2801b094c181400180020454002860705d60bd41448580800300143038031001a00ec08a800119760bac72082f50b02010405a856101da35fc1f182951f62031c06e40019f760454018800d0002018432a80cc800304542c0803b0062181c17a80b50412003401985b704c600e400080ed0696014c02ec2e306e5014e2c080cd02ce09446c48f010331000666e8caf19b6143c297834b1daa0ad434c8efb0c5e000201cc25906a20a0c19b81668067181c6658e9705d6181c17a8e0d016a0824019867b0de2041c2714031801a04542d8400d822a00ec0068cbb1c8200c42d08e5301f200e2020ce411cae095408c8df4807314d414e8edb0a9e0014461876104c6065c36f4031822a00ec0068cbb0b663eec17a8255007e08a411e400d9f76001408a803b00720bd4018800d0082168475f805d01f23ad4131825b0b2222e2020ce2d006e16cc762818309323aec33f8515162d003617a8041001a168402e8351016a234c104826300a603e4714405d8b0215841a5829304c2066c19c826280a700dc2878237183219cc07c869709ea3ac2018c115007600e417a8581012a3374657821d0a1e02c40188ec90ce61a5c27a8cd70696328a01ccccb000a3a64706850f006e017417a804100a63a4c1568e9103523a6c2d08e950072090c33c81ae8353154c30a82710351010617a80410b01046601b82bc801b0bd405a85b305ea014c00640af8afe07640eb8cda8077045411781d1049600ec2db81191b7d00ee125811503a2395c117825d05d6088c17482df1cb634b46d08e4b007616ec057823884bb0bd46fa81111f85092e08a81d11c823eec11942399cb6394412583c1062d088e28e82e900a230bc11c82eb04120b7c71d8e5b1c96155428585bb0ad21c5c28985cb083e3c3c12541d19f76045411782650446074412e82f484473eec1114265822a3eec0ea422f9f76045417a8581012a08bc1438e40845f045417a8581012a3e4c0eac2330556383208ac60705d60b2c01f82c5059e04540ce8265045e16942d6844505760ae4135861504e217fc14c817103a908be1658115007e08bc15d8020845f04540ce82cb045e0acc581826f05ca3eac00a802b1dc109be08a82cb007e09941628445056e17fc164422f859600fc08a8265033a0b141668453045e0aec15c826f170e2e143128b88859b0b2c01f811504ca0b1422282cd057209c430a8b88859b0b2c15d803e856f16bc15980af05a61a3c15b81d31c5a0efc68c42b799ba0efc642423f9f76067211ac34f056d04561678115046a02d208ac115047e181a08ac115042f0b2c05a4115822a0b3410b4275869209d2169ccd91c52074c72942d1917a2bcc03a8954853f336464280eb192909d61688ec31b1209d47594211853e084443f41d59a3207546b042b79b6236fc0ea8de0849b093469641c98392071c2738013036907366b28d2d04d234e2041c083069a0732159c2b31d7e0adc6b142d185a2078466f8c9504ea335a168ce2f1afa09d471242c985720aee1a68130845f362c679822f1af90ae67128eb5045e356a139c1c703920074629426b95723dc430f426584e6395a0e6c1cd1b7d020e041826b1cb2099473f40839cea3adc1348e4e80cf020c203806684d709c41358e3a856f0ef475d42739a5a08bc6fa424d9aca09cc679419d849a0672159ce85077e0eec6ae426d8566396471d826d1afd0ace15985c504d23632159ce7f04e63602017c473005d0a9600d82a4855b0d2c6ec42ab83a6332a0e2c1c51a8d0aa649a8075145d0a9601480b0853b067c0d18580853328243248a0a852f279469b89e6851302547c940cd8b0215840664207840e26f2143cf93046502b613c80ac83bf077c0e881d91c55077e6fa81df1ca90a0e14a868084af037c675816684a7095c6c082531afd095e12b86c884f303e40798d5e84b309646ba41638ac214f40b141ff938207fc44b41a98a6606a2133cd6504be34b2131c8c5118e1894461424b9cb639442118da0815b321407b80ac81d3098c64280e91929003e125800e84c703b40798cf283c7078c0eb8e5484c303e46ef425981da328a021c04304b2095c6c642238446)))) (q (q (ReplayFast.packedGroup 6 0x4fc787834f08760d9406a800681bb132c2f080050106037447e8af117420fec5e640d3807e132c002850501a6058419b85f9187e02d4186830f00de0b8c17082df0c0e053c00a813f1e1e0d3c00080070c4a29b421d836501ab087c2118d1c81a7189400280d90996034c06a40d98996189406c40dd807e1784041899881b3020c4cb40d78996035604188fa81a711ac2658001062a2dec577811b173d033e7b68fbf019d01de03b888e819f10047dc402f896a00ba066c28f01b9032627e8146815b1b8423d40918a32153a047cbc118520c22046c33b058606341a84083862a000203ccdb90b6501b6230813d0bbe105c25f806d194d01de312888c80db04f420b815b08c20dc436186ed0cd20f4c190406b82562652033c2d7081d01865f6819717b9012e561806e806f118401b40438582035434640419652185460b403b8bb6033a01bc4af035900c607880f718f1007e07a8cf0801b00340398077133d003648180791119000600680310002007c0d982cf059600fc0748118801b0034018801f0002090414081c8803f00040068031003e00dc01d806b1a760a6c2da857302161bdc033824680772aec273804a806f007c006803100020a340418001011e007a01ac0d70829007e018800d000215cc00286f7003e02d40e48246803f00042b98005016a000400680310ae600fc37b80050ade091c01a81b51dfa0ba400d82eb003e10cc037806d020e03cc3e44035806a332a018c00d006200dc69f4031800a00042b980b5000200340d0803b02de16ac00280370ae6167c2d4803104c601040e48274807700042b98037000a003401d8c39038d00ee0008573006e0014006803b18ba135c0208273008500de1628005000203a401b800d000a023403085b500d200042b78573007e30741238aed0fda0a2c1a8804913a607b41cd839918520ee42fc8f990d8a0c3403782e3000e2c4c083408d800202bc01b8005007601b60008fa10ae6098c01f805305d23bf417584331b3a01bc06c810680c301a46244037800200340028573016a166c0b6801f8a2e14ec2d4856d03421d3c2b98d6b0026007400f806d036a091c614801101a6065201ac10f19090036006803501d9003600080370b3e003412380cd00c100360008523009600d40308001006e16741ec858f0b22166c2cf855d028a02b400682470ebe023412b84530ae210c2046c061006e00d42c788bf118600042ce859b0b3e15740f482090d7e0242006c001006e167401a806107b2163c2c8819f0a463e8c006833f01bd00360008523006e167c2cd80ad0b3a051401a80610b22157445c800d0476047a01ac061006e1644000859f006a03241fb8c4102220232064c061000200dc2cf80c9048e033608a855d0b2208040d1859d07b2162409386b6819300d4000808f8a46012e02580c8806b018401b85910002167c06683f7188200d4082808c806b018401b859100020334620809f0b3e166c056859d07b2163c2b3808f001a2b4c56781f10069033600080370b3e01842ce83d90b1e164408e8123019a091c2b98452819b067c2918fa303021144064c5730369024674a8d871d7a168c729408f834600343f24061800215cc000809100c2148c60e4061800200dc2cf803f011e2f042cd80cd000a00042ce8453007e167c131829701420182052c00504c5024601b80010b36167c056859d000a023c0a28262811f001405a4083848e0244081804716a501860308cf2806f000404180370346060c2b9873900520d6c0478291029d01c62af822680c3351c0788d5e806f020c00080370476148c0bf4037800a018405285b5000215cc01f80830abe02bc5768167006e01c425c81850bf2059419a83b7054e03247cc86c480e300042b980a500c216d400280af006e01c401f80cd04c60fbc0c2806f052e02846a38d6504ce335419a82a70c9e02ec30a83891621061600080830abe07b41024037807e01843f680cd006e098a064c3e1077100de14b80a11a8e346464280c9006e19fc3398fc0814b00040308083036615cc01f855f000a0b140df823504c6335412680a1014a2772030c0010106018428b8001047605fe2af81b5002a1af43868c2880c300042b9803f000216a40308083000a06145768167000a169c04585a90abe068c0f6808700221af40a78c29072a0e9479c8195054e17e47cc817f0b720c320c2c0950cdd059e6288c65044230b20abc0a9117905160a281571d2a09e466c415781ea03dc6654061800216a403085a7000a15cc131803f015e0a5c05081459a8e09e464240af800a03a2056c0af1c8202bc056410f841e3312056c1e31975020e000810f033e02b404181850bc2038c0c140ad800a02b2083cd011aba108c6b340d982e229b43128144815b02b4000810f010606a40cd85230ae600fc0da81070026005402580d904c6335414b82a10676028406d8d470796055a06cc0af0dba036471d41579aca34b469c8c850ab20622056c0010b4e043c041819b0ae600fc62c8107015a06640208167054102b61318297015a055a0b3c167007d06a600682a319aa01042b98198833700040878245016906661fb8523007e06d4158804b1c82332c6a380af01ea169c74a4107820e0734107819881b3083c7204083859e000408785ab01160904291819f036a004c00a819b058a) (q (ReplayFast.packedGroup 6 0x9c00c80b117ad01ce76c81371bf5011e49388990f5a27f44e280731f460d2c02340778952293201cc0050071019e4be868914e900e6165843900710196344871d089a29fa01cc5f90caa00e47bc85d705c6376c0ae8067052d00e62fc8f790bae17542e882e305d6376c01c83370ae63e347ab8f6b01fe033c03081f703f20a9406384ff002e01940a18f39018900e67bc82e30bf200e2033c06f004229644ad85fd03dd01960288f930a050186175807a80bb1a0c29f4047855e02f46508d7303da38f2021cb0f006a2792010c0211f420b1402e80e500de117c01a84cb0a0a035406b831d008e0554041803f1ef215cc2e185d100ca1b64030862500ce10040468357027a20d45da8043174d019e5f78baf0b2604f403c40618db2117c20b806700c22fda033c6d908be10040468357027a20c45d98ba50087101c0214061895a2fb45d6859301c201842d9406588be01943128aa10fba2a1c3ef8deb1ec617740d286fc80cb117c20b87d915622a7c08485f11bd602342d986f915323c242038aa6808f00d402380670c4a2f340328ba080cf2f2c5cf80658802178a030c3ef06d5011e3a68a908043132c01080010caa0be4023815300ba01bc22f84ad00ca08247bc857311560c642e180ff09221ac437a806100ce189403b8f350882023441b8bb502b22e9a03bc45f10c22ebc19584370db2100c5f7815917bd019e22f862711e2024c1988cbd0db21be46f5885d17da05645ee406580421954023815300ba01bc256803f01420184065840100ca18945d7832b01a626a2032c05d095a00fc050804702a60184065840100421954037845f17ee2eb4478813d00ca269a030c05d00421954023806f08be01843128b891bd6019c4c04061970e2e645b78401065e178a010c04702a60174037845f0a0a01dc01f8f790ae60b2c2e8806100420c7436c807d017a05e465e86f91bd61fc41f785b302f6163c42a407d80de0174023806100420c7436c803501c601dc01f8f790b860704165845f12f210040468357027a20445b5819716d1018602e804700de01dc01f8f790b8607042e882cb0ae6018431284cb0002117c25680d9017a037418c8bcd0d5e1004051863b011a18e47d780fd071204b409d82af00f9037622f832508ce063c36c8bdf10be218406e8bee81b30174023806f00ee00fc7bc85c303820184312898080ef0184023815300ba01bc22f8035095a132c050808300ee0084071831d0db2036420080cb06ae04f45b340d990762dd45e380cb19a21d5c1f78491070501de31284cb1ed22f3420080ca80c3011c02e806f08be00d426580d90042038c18e86d901be020c03b803f0802100c165885b00c1037e5bd8bcb08822e7a06cc04700ba01bc22f80d9007e3de42b982cb0b86174406f8bd91732063c5fb40df8382054c22f80df1bd61be465e88f112fd037e2568b8710b621745e5846708fa2f745f680dd82fa101c79c85b681b3011c0a9805d095a132c050808316f6032c2008bca808f011c32a805d00de00d406c8625154218ec095894881b301740378035153e18ec0958946808f01740378035095a132c023803f010624f47da8a88808f132c07281951ef215cc16580cf05d63dac7ab8b3500f6031c71081fb156e011c6b8846914de24ec5268a4e81af0b140ca835080ef117c3f883570df204f465e807681a7054c22f81370fc2019430940778c662dba032c12b0cce19a4032855b025d019e37e855b0df6019437c8cbd02a604ac09b8cbf060a05aa02ec05d00de00d4265800500ee034c3128655121a019c06ac195076d019e312815300ce1c24095888e81a700d402e800500ee01bc32a891d121623cc26f812b111901de45986250caa22d2033c8f50d5a23aa02ec05d00de019c03b8153000a1db43b586b3063a23dc4768ac10e1204ac440405d80ce001402e4077806a0014457406780ce01bc01a84cb000a065403b8fa100420c74041803f1ef215cc16582eb0492033c59a81ef1ed6158443f80c71c4235c203bc4cb000a020c01f8f790b861a2403b406780de00d400288b3000a055401a84ad10f204ac456813900ce06ac18a85c3024902364508ee704fd01ee03d824e80bb18dc47d405b8a8a241201ac4cb00b60b2c02e833b0192023428285731ef217441758f57034607d40848f631d1a16cc29d8f39006a0a9a02ec05b01a6178400285731ef2170c2eb806f01ae017406a40d782560ed437186350e6e2b8c77c88f481ab0b2c2b980cf000a26644af888f1302263418f82af037236f41a58f790596390c17587031ead034e02d85731ef2034c02ec33700b9034e02d84cb1ef2175c1cf806f0b8615cc16584ad05d63d5c59a84ef0ac216cc2d883ef0a8602442668c5f02fa1be437e812b03861bac4fd85ed132e25fc45889ae819f317461285b080b700fc06780d30676061c16280d502c2016c2fc8c3f016a05c4186806f05c60b8416f860706ca001c2b3812b0846223c1d689a881ab0374067c03f01a60cec1628187019e05842fc8c3f016a0c3403782e305c20b7c30380070ace189453683650256108c4d383ad1119033e31280d301b2132c06a8001062a2bbc1588073019e2f2a06ac18701ad034e01f80d3099603740b0833700b6001428285f9187e02d40b8830d061e01bc00082e305c20b7c303814f002a) (ReplayFast.packedGroup 6 0x3401f809f17820c242af81e902e2229a02ec00d007e0154115800b044a027c5e083090abe07a4011805d00ee001401c859b0b9e38646d7834b1c1e1854006803f02e207cc0094077801a00fc02a8225001608ac04f83090b4e384c00280771c220afc0438cac80ef002c006803f013e0c247118f11002a30fc047405d801a00fc02a822b0016089404f83090a2e00143968087195a169c5618e1306ce0afc708405580160174706807d000212dc00280771db6015472081d3199619041d1808680ef002c000800500ee014a03ec00500ba003401f8001096e0c040438ccb00f7084c05482d080bb0174006803f0002001403d80a102ad01ee25b800d007e0884005889301e632bc180808680f3001403b405d801a00fc00080050442017403bc72d010d017625b800b195e014c0eb8edb1bea01561808eb880a317e400688f91f11002e006861b001a0bac02882df002a181c005814f066a0172005c05105be0bac0054051801a0ba477e82eb086600fc02a801500a2181c614806f009e0d3c08981e7043237446c884231bad013e372804f0f92041c1078da5084639da02ac00d0c35013e0278055087501b67058f710c09006e00d806c80e7006c7d1406180361ada01cc01b1e7100ce00d84fe805b018409840298b560672011c1a3033e2f5c2cb4021817e04cc70f401b80f2008425c8081003600a4276800d007e0014059802300e600b42c9859d0716155c0da808e805b001401084b9010213141ad841b02da00b426385f908ee12947cc83b6805b022c0068005016600fc00d84ed036a00e2011c00d000a02cc01084b9003600b401484ed00463b8463681b50339008601085e100ed008603c803300421efc31287bc804301e403780050066008442c877700f617e403e87d7105e0cbc09e848d02561aea03ec00d09ee00a40648203066e183203dc00d007e020c4214079810212dc7c081910102102c04585930cfa0e2a03bcfa101c501ce2d5859f011500e6014808f0b5600fc27b8029033a0c2401c820280db07f40b9406180c208b41158d0c80c3340c1188db680bf02d41844055841a33f42118d3c809f089410c8da30846398a022cd071a12087c681403b842a3ecc08b403984fa09ec0b640379152224c344887a80671f040108874805f26ec01a89348033229401a89188027229c010891a801b001401780190026003401c84b711762b644a78ae102aa11c47268ae3006611cc77f89070252294465c8f3e806712dc7268ae3129e01bc3b18a5103223b2c56d82ff15b900be2b18037003200bc009800d00de12c4019806f096e21ec4af895d008a06441658ecb06a2254c02f803b1f02255a022c95d08c624dc77886670e5a3de477280451b5100de0d38012805f004c25b8019001a00e44a88e4d15e22bbc238803700de11cc77f8907025200ba01bc03912a200ce09c871f0b863de2017ca53065e0f3a00cc00d0f3e1e8400982cb06d21cb42b98f790a0a00bc3a789db04260bac03787291ed62774205809f006e277a009c00d00262b7c00c8013001a275a009c013006615cc30385c302721c7c023c5d700dd00ce00689e30026003401c89d9006617844f3862513c900ce44989bd1de232f437c8f6d13b9004e006801312b600662b1802080272484006c0391a42011c25b8033059615cc1b4872d003200bc2828e4d1ef2018424d85f70bea01bc2e182eb0026005c00d84ff166a1ca47b181cf0816150c0a1853708ba013c02a812b076a1b8c77286350e6a02340068965029501564fd806500aa260c4c281b1130d015602a85ed134e14e44a383db135d015602a87330e6a32f47728f2503d61092032c883110e06c4442404f82920554027806500cf26844d481b11361013e44788f5116a1a7c1e7808902523bfc0374033808e12dc2658d2100720824165857306d21cb400c802f0a0a39347bc849b0bde127c2fb85f5010e01bc03085c305d6105c0098015002e006c7ab8b350ea605a40e78f630b6614ec0a18543081614dc06d871308ba1344153831d009e177c033803306361ac437a862b00f217b403e80730e66270c4e3865f1391019e44c8891113a226c44f84af00d9013e4538a2500f6292a023c039008e0b2c2b980190a0a3de421385c305d6175c2e88f6b1eae01bc1cf8021013e0a9404a87530b6616c42a1804f00ce01dc1da8ee50e6a023438e8bbc811b176c2f64077897e150c1f784b1082e175c010839f0b8627ec4c48995111626e40aa85f10bda1ccc39a873b197a1ad43238f250762251403b820b02b2269437f89ac80ef040407d82af017625f402f82a7031605046b54067977e1c744dd404f8bc23e8446984d700ce02c46608d70808f00e41658573003214147bc85c305d6175c2e88f6b1eae01bc1cf80950ea616cc2d883ef0a86011c0278077011a024c50b86251429024e0dd855b0c6a1bf439f87f118c6291a046c8a3114901de3488930809f29244538a1900ee24d2023c5b1054a17847d088d309ae1d2402380b1116e33040cb8d7103fe282449288970cee2702017c72d0ae600bc027407d8bb6247c494832908da15142f687330e76070c77686170d3a15dc367892c80f724d44e88a2f0cee15140bb80bb017a28fc7448a0a80f3249c5128899138a286c23885db026e151405c8c68804f289431f8a228033))) (q (q (ReplayFast.packedGroup 5 0x1674006850105ea159c1a58009010e193c01b86150092231c1038b0714b6030458240498fda140c0298545009201dc48240379aca349410f8d5280071cb425b81910326007c00685010986012c2da84d3009a058c2218009010e02b40388003006d00c61a78193001a140402782eb05ea003c28f86010e5a12dc011834b00e6170c0c8801f0772130c2a185a70b362b0c02584d300f6024427584430c820544004803100e2193c17682a706ca02ec02b812b0c3a081c4e185ed0e661cf465e80ab02ea31a4448405780ce019430a8d6f1aa603e4647404f83260034280834f001e0d2c011800b05ea001c2af85e90fda169c2cd84b70a7e017c0308031002d003e123800f0a460bac02784b50602015a027c247001a01bc02c82e9009d01ee25b847f09a501e625b82c5001a130c03c8ee1090a01c202dc55f00b501de3f682b100ee34540f08c8280ef08ac6bd80e7195901b60068ee100f60bd2030c60900c2181a008c0110019018e03b800c80b7016c00640618bea018202aca9907e22a9a018c53b1865007e036840b001a0154031844709a5000e00f8003010200c4649406d8816164c0458088803f01b400f408b81320034068827b011600fc02e840b0b260a4420285b5163212dc1bb8455024101160478045044a076a047c0451bb208ac6d7408d85ba0bc2045c27b0132164c205808b0b6601742a0408b8816164c14884d30bf212dc304844705ce025a044c3eb07d2111c79640318c3200c2040c0f101d6320a036c0ef00d9007e16380f9003d01b630c82c701ce353200bc209002d017e104806c807f082402f400d801a00fa03fc209019901c6104807080fb082421f407b8412029a03cc2090e810046104801080c708240314077841207a2034c209050901761048c2880b7082435e405584120f72028c2091c15013610484528093082437b401b841206d200bcce105410026004800d007e015411582250016027c5e083090abe07a400280170e5a01e403d8cac802f0a5c05080a48013002c02e80090a060014006803f00aa08ac112800b013e0c245e0855f010e07b404786bd187e0d44037872d001a00fc04785f906122f042af86bd0186053c0118f99032a014400d82e305c201340038d9b08463842004c0050016003401f8055044a08ac04f8bc1019a3864139828b1c1e1854184846f1af601743f6855f03d200240438cad01ce016c48e4009801a00fc005809f178209cc1458055044a08ac0668e191c1e1854184846f1af606dc626855f03d22bac03b80e701d632b40f28e131aae01a403f86870742012400b80ab00121cb42b5813502860e7c0a6802e80ef) (ReplayFast.packedGroup 4 0x3428f86030c0200440d180730012132405782e302ba01a401382fb1855007e525803518090026007834f0011000e007800d0046064c0018a6d0046000c011801f0016009200fc55f00c6003c01181930ace1cb400f8029004224cc45289cf146a28f451680bf07ea010403a80b68043170c01088b300562232010c5c300422a7c54c8055073a011a010c1530062269c5ee8bed00ea0fe401040318b8603044d7802b8d12011a014cbfd149624745fb80c11561009625b800d0a7e182402e85f50c1e0094308808c8047003c002819480370d3c007401580620032008c00d066e0cec028400f8046157c057800d002215bc00a809d0136006c08680290c02180c00784a500760002014c0230abe004404d80150ade006c057800d007a0b141a4807900a23e24000853f187e0b84015802900dd00f6011855f002200542b7801b015e01140064023815e008c006401b8036003201dcc3b04563082014cd8f0456079a011c00b0075000e0018f870052003428080230006325c303800b0b4e00c600385e90fd900a600180230c0e16ac64b402380060bac007c00d1f0e325c280800f0052091a007c03d1f0212dc03c83b900da0d4402d8601013611fa001c00d03260644280834f00460d2c007801f009e170c17582f50a3e01cc39680310006)) (q (ReplayFast.packedGroup 3 0x91a000c00f0006004400d802102be157c0318009031a06440d180af001a008c037800b0c9e001c00080150b3600dc30a802f00260064028805d002e00746b540198bf20c3416d82e100720d940438521084604ac1548c888003000400c801f00860ac430a8d15006e166c03f87f90fd9008e2b7800f0006004400d855f00c6008400481910992068c057800d0832173c25c80330a7e01c4005807d002e193c01b853b0c2a005400f402180060044264800d0c06008416281b300a2021403840218016000c008800d0c0200240078191015e193c010803501060b8c2eb82ed02ba01bc03583648043003c00181910002) (ReplayFast.packedGroup 1 0x28003069e002c0068001007d000e000800d0a02002c0164001801602bc0078001069e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24200 : (runProg 6 (evenMask 217) (s24200,get4 s24200 0) p24200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [40] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h90 h92 h96 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u96 (R u92 (R u90 Z1440 90) 92) 96)
  have u84 := (R u96 (R u92 (R u90 Z1450 90) 92) 96)
  have u76 := (R u96 (R u92 (R u90 Z1451 90) 92) 96)
  have u124 := (R u96 (R u92 (R u90 Z1452 90) 92) 96)
  have u94 := (R u126 (R u96 (R u90 Z1558 90) 96) 126)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24200 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4346,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1090,(R (R Z5107 u78 78) u102 102),Z1090,Z1090⟩,⟨Z2064,Z5856,Z2064,Z2064⟩,⟨(R u126 Z3189 126),Z7416,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4740 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1180,(R Z5252 u91 91),Z1180,Z1180⟩,⟨(R u45 Z2307 45),Z6718,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3501,(R Z7603 u94 94),Z3501,Z3501⟩⟩,⟨⟨(R Z379 u16 16),Z4870,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1474,(R (R Z5392 u84 84) u102 102),Z1474,Z1474⟩,⟨Z2522,(R Z6908 u94 94),Z2522,Z2522⟩,Z3762⟩,⟨⟨Z758,(R Z4978 u76 76),Z758,Z758⟩,⟨Z1849,Z5554,Z1849,Z1849⟩,⟨(R Z2812 u56 56),(R Z7098 u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩,(R (R Z4060 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4412 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1107,(R Z5143 u78 78),Z1107,Z1107⟩,⟨Z2174,(R Z6038 u16 16),Z2174,Z2174⟩,⟨(R Z3262 u128 128),Z7439,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z261,(R Z4762 u78 78),Z261,Z261⟩,⟨Z1196,(R Z5291 u102 102),Z1196,Z1196⟩,⟨(R u109 Z2326 109),(R Z6767 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3559,Z7662,Z3559,Z3559⟩⟩,⟨⟨Z404,(R (R (R Z4905 u76 76) u78 78) u84 84),Z404,Z404⟩,⟨Z1584,Z5430,Z1584,Z1584⟩,⟨(R u113 Z2554 113),Z6941,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3822⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5028 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1881,(R Z5662 u91 91),Z1881,Z1881⟩,⟨(R u120 Z2872 120),(R Z7206 u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(R (R Z4128 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4532,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1134,(R Z5178 u78 78),Z1134,Z1134⟩,⟨(R u43 Z2225 43),(R Z6248 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3388,(R Z7503 u94 94),Z3388,Z3388⟩⟩,⟨⟨Z310,(R Z4793 u84 84),Z310,Z310⟩,⟨(R u120 Z1231 120),(R Z5322 u84 84),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6801,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3649,(R Z7785 u94 94),Z3649,Z3649⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4929 u76 76) u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1612,Z5475,Z1612,Z1612⟩,⟨(R u113 Z2617 113),Z6966,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3866⟩,⟨⟨Z960,(R Z5059 u78 78),Z960,Z960⟩,⟨Z1962,(R (R Z5706 u91 91) u124 124),Z1962,Z1962⟩,⟨Z2942,(R Z7312 u16 16),Z2942,Z2942⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4648 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1157,Z5213,Z1157,Z1157⟩,⟨(R u43 Z2244 43),Z6384,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3454,Z7570,Z3454,Z3454⟩⟩,⟨⟨Z351,(R Z4818 u102 102),Z351,Z351⟩,⟨(R u92 (R u90 Z1336 90) 92),(R (R (R Z5360 u84 84) u91 91) u124 124),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u49 Z2496 49),Z6857,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3712⟩,⟨⟨(R u109 Z660 109),(R Z4952 u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1754,(R Z5500 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2720 113),(R Z7004 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z3988 u84 84)⟩,⟨⟨Z1005,(R (R Z5082 u78 78) u84 84),Z1005,Z1005⟩,⟨Z2026,Z5796,Z2026,Z2026⟩,⟨(R u107 Z3037 107),(R (R Z7365 u16 16) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R Z4254 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4358 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,(R (R Z5112 u78 78) u124 124),Z1095,Z1095⟩,⟨Z2082,Z5972,Z2082,Z2082⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),Z7420,(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4745 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1184,(R Z5260 u102 102),Z1184,Z1184⟩,⟨(R u45 Z2311 45),Z6724,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3517,Z7635,Z3517,Z3517⟩⟩,⟨⟨Z384,(R Z4878 u102 102),Z384,Z384⟩,⟨(R Z1513 u94 94),(R Z5403 u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2526 49),(R (R Z6923 u16 16) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3773⟩,⟨⟨Z775,(R (R Z4997 u76 76) u91 91),Z775,Z775⟩,⟨Z1858,(R Z5565 u102 102),Z1858,Z1858⟩,⟨(R u120 Z2818 120),(R Z7140 u94 94),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R (R Z4076 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4484 u91 91) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1111,(R Z5159 u78 78),Z1111,Z1111⟩,⟨Z2178,Z6056,Z2178,Z2178⟩,⟨(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64),(R Z7455 u94 94),(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨Z267,(R Z4768 u84 84),Z267,Z267⟩,⟨Z1201,Z5298,Z1201,Z1201⟩,⟨(R u45 Z2330 45),Z6779,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3578,Z7673,Z3578,Z3578⟩⟩,⟨⟨Z459,(R (R Z4912 u76 76) u78 78),Z459,Z459⟩,⟨Z1588,(R Z5447 u91 91),Z1588,Z1588⟩,⟨(R u113 Z2558 113),Z6946,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3842⟩,⟨⟨(R Z904 u26 26),(R (R Z5035 u76 76) u102 102),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1885,(R (R Z5681 u91 91) u102 102),Z1885,Z1885⟩,⟨(R u120 Z2879 120),Z7272,(R u120 Z2879 120),(R u120 Z2879 120)⟩,(R (R Z4142 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4592 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1143 u94 94),(R Z5186 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u107 Z2229 107),(R Z6276 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3399,Z7509,Z3399,Z3399⟩⟩,⟨⟨Z330,Z4799,Z330,Z330⟩,⟨(R u96 Z1241 96),(R Z5329 u84 84),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6812,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3656⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4936 u76 76),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u96 (R u92 Z1656 92) 96),(R Z5481 u102 102),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨Z2652,Z6974,Z2652,Z2652⟩,Z3881⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R Z5066 u78 78),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1969,(R Z5726 u102 102),Z1969,Z1969⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7318 u16 16),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩,(R Z4208 u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4672,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1161,Z5217,Z1161,Z1161⟩,⟨(R u43 Z2248 43),Z6464,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3463,Z7574,Z3463,Z3463⟩⟩,⟨⟨Z356,(R Z4823 u124 124),Z356,Z356⟩,⟨(R u92 (R u90 Z1347 90) 92),(R Z5366 u84 84),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u113 Z2507 113),Z6871,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3721⟩,⟨⟨Z688,(R (R Z4958 u76 76) u102 102),Z688,Z688⟩,⟨(R Z1779 u102 102),(R Z5523 u91 91),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R (R Z2756 u56 56) u62 62),Z7011,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,(R Z4004 u91 91)⟩,⟨⟨Z1063,(R Z5088 u78 78),Z1063,Z1063⟩,⟨Z2046,(R Z5808 u124 124),Z2046,Z2046⟩,⟨(R u64 Z3063 64),(R Z7372 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩,(R (R Z4268 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4374 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1099,(R (R Z5131 u78 78) u91 91),Z1099,Z1099⟩,⟨(R u120 Z2094 120),(R Z5993 u94 94),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z3211,Z7427,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z221 65),(R Z4751 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1188,(R Z5265 u124 124),Z1188,Z1188⟩,⟨(R u109 Z2315 109),(R Z6732 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3524,(R Z7652 u94 94),Z3524,Z3524⟩⟩,⟨⟨Z390,Z4888,Z390,Z390⟩,⟨(R Z1517 u94 94),(R Z5411 u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2530 49),Z6932,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3799⟩,⟨⟨(R u96 Z813 96),(R (R Z5004 u76 76) u102 102),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1866,(R Z5574 u124 124),Z1866,Z1866⟩,⟨(R u120 Z2822 120),(R Z7175 u16 16),(R u120 Z2822 120),(R u120 Z2822 120)⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4502 u91 91) u124 124),Z35,Z35⟩,⟨Z1115,(R (R Z5166 u78 78) u102 102),Z1115,Z1115⟩,⟨Z2204,Z6070,Z2204,Z2204⟩,⟨Z3326,(R Z7459 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4778,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1213,(R Z5311 u124 124),Z1213,Z1213⟩,⟨(R u45 Z2336 45),Z6787,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3604,(R Z7770 u94 94),Z3604,Z3604⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4916 u76 76) u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1592,(R Z5453 u91 91),Z1592,Z1592⟩,⟨(R u49 Z2587 49),Z6955,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3854⟩,⟨⟨(R Z908 u26 26),(R Z5041 u76 76),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1890,(R Z5688 u91 91),Z1890,Z1890⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z7298 u16 16) u94 94),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4612 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,(R (R Z5196 u84 84) u91 91),Z1148,Z1148⟩,⟨(R u107 Z2235 107),(R Z6314 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3432,(R Z7532 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z336,(R Z4805 u102 102),Z336,Z336⟩,⟨Z1254,(R Z5334 u84 84),Z1254,Z1254⟩,⟨Z2479,Z6824,Z2479,Z2479⟩,Z3675⟩,⟨⟨Z618,(R (R Z4941 u76 76) u84 84),Z618,Z618⟩,⟨(R (R u96 (R Z1675 u94 94) 96) u128 128),(R Z5487 u102 102),(R (R u96 (R Z1675 u94 94) 96) u128 128),(R (R u96 (R Z1675 u94 94) 96) u128 128)⟩,⟨Z2681,Z6978,Z2681,Z2681⟩,Z3885⟩,⟨⟨Z990,(R Z5072 u78 78),Z990,Z990⟩,⟨Z2008,Z5738,Z2008,Z2008⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z7325 u16 16),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩,Z4228⟩⟩,⟨⟨⟨Z141,Z4692,Z141,Z141⟩,⟨Z1166,Z5224,Z1166,Z1166⟩,⟨(R u43 Z2252 43),(R Z6588 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3488,Z7583,Z3488,Z3488⟩⟩,⟨⟨Z363,(R Z4843 u91 91),Z363,Z363⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5372 u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u113 Z2512 113),Z6889,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3735⟩,⟨⟨Z696,(R (R Z4963 u76 76) u124 124),Z696,Z696⟩,⟨(R u43 Z1789 43),(R Z5531 u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2773 120),(R Z7054 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R Z4020 u102 102)⟩,⟨⟨Z1068,(R (R Z5094 u78 78) u102 102),Z1068,Z1068⟩,⟨Z2050,(R Z5823 u102 102),Z2050,Z2050⟩,⟨(R u45 Z3121 45),Z7399,(R u45 Z3121 45),(R u45 Z3121 45)⟩,(R Z4292 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4396,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,(R (R Z5137 u78 78) u91 91),Z1103,Z1103⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6008,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3255,Z7431,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z232 65),(R Z4757 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1192,(R Z5282 u124 124),Z1192,Z1192⟩,⟨(R u109 Z2321 109),(R Z6748 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3547,(R Z7656 u94 94),Z3547,Z3547⟩⟩,⟨⟨Z397,(R Z4895 u124 124),Z397,Z397⟩,⟨(R (R (R Z1541 u26 26) u32 32) u62 62),Z5424,(R (R (R Z1541 u26 26) u32 32) u62 62),(R (R (R Z1541 u26 26) u32 32) u62 62)⟩,⟨(R u113 Z2550 113),(R Z6937 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3817⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5011 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1876,(R Z5585 u124 124),Z1876,Z1876⟩,⟨Z2839,(R Z7181 u16 16),Z2839,Z2839⟩,(R (R Z4112 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4520,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,(R Z5172 u78 78),Z1127,Z1127⟩,⟨(R u43 Z2216 43),Z6140,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3353,Z7489,Z3353,Z3353⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4785 u84 84),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R (R Z1225 u32 32) u56 56),(R Z5318 u84 84),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6795,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3633,(R Z7776 u94 94),Z3633,Z3633⟩⟩,⟨⟨(R u43 Z522 43),(R Z4922 u76 76),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u96 Z1602 96),Z5459,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2604 113),(R Z6962 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3861⟩,⟨⟨Z941,(R (R Z5048 u76 76) u124 124),Z941,Z941⟩,⟨(R Z1939 u102 102),(R (R Z5695 u91 91) u124 124),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2893,(R Z7305 u16 16),Z2893,Z2893⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4632 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1152,(R Z5203 u84 84),Z1152,Z1152⟩,⟨(R u107 Z2240 107),Z6332,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3437,(R Z7536 u94 94),Z3437,Z3437⟩⟩,⟨⟨Z347,Z4812,Z347,Z347⟩,⟨(R u90 Z1286 90),(R (R Z5352 u84 84) u91 91),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u49 Z2490 49),(R Z6850 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3688⟩,⟨⟨(R u45 Z633 45),(R (R Z4946 u76 76) u84 84),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5493,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2694 49),Z6988,(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R Z3976 u76 76)⟩,⟨⟨Z996,(R (R Z5077 u78 78) u84 84),Z996,Z996⟩,⟨Z2018,(R Z5751 u124 124),Z2018,Z2018⟩,⟨Z2999,(R (R Z7334 u16 16) u94 94),Z2999,Z2999⟩,(R Z4242 u124 124)⟩⟩,⟨⟨⟨Z161,(R Z4734 u76 76),Z161,Z161⟩,⟨Z1176,Z5234,Z1176,Z1176⟩,⟨(R (R Z2294 u76 76) u124 124),Z6713,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3495,(R Z7599 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z372,Z4853,Z372,Z372⟩,⟨Z1466,(R Z5385 u84 84),Z1466,Z1466⟩,⟨(R u113 Z2517 113),(R Z6901 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3758⟩,⟨⟨(R Z748 u16 16),(R (R Z4971 u76 76) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1837,Z5537,Z1837,Z1837⟩,⟨Z2807,Z7069,Z2807,Z2807⟩,(R Z4040 u124 124)⟩,⟨⟨Z1077,(R (R Z5099 u78 78) u124 124),Z1077,Z1077⟩,⟨Z2056,Z5842,Z2056,Z2056⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7411,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4348,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1091,(R Z5108 u78 78),Z1091,Z1091⟩,⟨Z2067,(R Z5861 u124 124),Z2067,Z2067⟩,⟨(R u126 Z3201 126),Z7417,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4742 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1181,(R Z5253 u91 91),Z1181,Z1181⟩,⟨(R u45 Z2308 45),Z6719,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3503,Z7607,Z3503,Z3503⟩⟩,⟨⟨Z380,(R Z4873 u124 124),Z380,Z380⟩,⟨Z1475,(R (R (R Z5394 u84 84) u102 102) u124 124),Z1475,Z1475⟩,⟨(R u49 Z2523 49),(R Z6917 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3763⟩,⟨⟨Z772,(R (R Z4993 u76 76) u91 91),Z772,Z772⟩,⟨Z1850,(R Z5560 u102 102),Z1850,Z1850⟩,⟨(R u120 Z2815 120),(R Z7109 u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4420,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,(R (R Z5145 u78 78) u124 124),Z1108,Z1108⟩,⟨Z2175,(R Z6040 u16 16),Z2175,Z2175⟩,⟨Z3263,Z7440,Z3263,Z3263⟩⟩,⟨⟨Z262,(R Z4763 u78 78),Z262,Z262⟩,⟨Z1197,Z5292,Z1197,Z1197⟩,⟨(R u109 Z2327 109),(R (R Z6770 u16 16) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3572,Z7663,Z3572,Z3572⟩⟩,⟨⟨Z405,(R (R Z4906 u76 76) u78 78),Z405,Z405⟩,⟨Z1585,(R Z5443 u91 91),Z1585,Z1585⟩,⟨(R u113 Z2555 113),Z6942,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5030 u76 76) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1882,(R Z5675 u91 91),Z1882,Z1882⟩,⟨(R u120 Z2873 120),Z7215,(R u120 Z2873 120),(R u120 Z2873 120)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4536,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1137,(R (R Z5180 u78 78) u124 124),Z1137,Z1137⟩,⟨(R u107 Z2226 107),(R (R Z6260 u16 16) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3392,Z7504,Z3392,Z3392⟩⟩,⟨⟨Z320,(R Z4794 u84 84),Z320,Z320⟩,⟨(R u96 Z1235 96),(R (R Z5324 u84 84) u124 124),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6806,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3651,(R Z7788 u94 94),Z3651,Z3651⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4931 u76 76),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1614,Z5476,Z1614,Z1614⟩,⟨Z2628,Z6967,Z2628,Z2628⟩,Z3868⟩,⟨⟨Z962,(R (R Z5061 u78 78) u91 91),Z962,Z962⟩,⟨Z1964,Z5719,Z1964,Z1964⟩,⟨Z2946,(R Z7314 u16 16),Z2946,Z2946⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4652,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1158,(R Z5214 u102 102),Z1158,Z1158⟩,⟨(R u43 Z2245 43),Z6420,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3458,Z7571,Z3458,Z3458⟩⟩,⟨⟨Z352,Z4819,Z352,Z352⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (R Z5362 u84 84) u91 91),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u49 Z2499 49),Z6863,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3715⟩,⟨⟨(R u109 Z663 109),(R (R Z4954 u76 76) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1755,Z5502,Z1755,Z1755⟩,⟨(R u113 Z2725 113),(R Z7005 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3990⟩,⟨⟨Z1008,(R (R Z5083 u78 78) u84 84),Z1008,Z1008⟩,⟨Z2032,Z5802,Z2032,Z2032⟩,⟨(R u107 Z3042 107),(R (R Z7366 u16 16) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R Z4256 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4360 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1096,(R Z5114 u78 78),Z1096,Z1096⟩,⟨(R u120 Z2083 120),Z5976,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),Z7423,(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4746 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1185,Z5261,Z1185,Z1185⟩,⟨(R u45 Z2312 45),Z6725,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3519,Z7636,Z3519,Z3519⟩⟩,⟨⟨Z386,(R (R Z4880 u102 102) u124 124),Z386,Z386⟩,⟨(R Z1514 u94 94),(R (R Z5405 u84 84) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2527 49),(R Z6925 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3793⟩,⟨⟨Z776,(R (R (R Z4999 u76 76) u91 91) u124 124),Z776,Z776⟩,⟨Z1859,Z5566,Z1859,Z1859⟩,⟨(R u120 Z2819 120),(R Z7141 u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4488 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1112,(R Z5160 u78 78),Z1112,Z1112⟩,⟨Z2201,Z6058,Z2201,Z2201⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R Z7456 u94 94),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨Z268,Z4769,Z268,Z268⟩,⟨Z1202,(R Z5300 u124 124),Z1202,Z1202⟩,⟨(R u45 Z2331 45),Z6780,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3579,Z7676,Z3579,Z3579⟩⟩,⟨⟨Z472,(R (R (R Z4913 u76 76) u78 78) u102 102),Z472,Z472⟩,⟨Z1589,(R Z5448 u91 91),Z1589,Z1589⟩,⟨Z2575,Z6947,Z2575,Z2575⟩,Z3845⟩,⟨⟨(R Z905 u26 26),(R Z5036 u76 76),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1886,(R (R Z5682 u91 91) u102 102),Z1886,Z1886⟩,⟨(R u120 Z2882 120),(R Z7293 u16 16),(R u120 Z2882 120),(R u120 Z2882 120)⟩,(R (R Z4144 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4596,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1145 u94 94),(R (R Z5191 u78 78) u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u107 Z2230 107),Z6296,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3412,(R Z7513 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z332,(R Z4801 u91 91),Z332,Z332⟩,⟨(R u120 (R u96 Z1242 96) 120),(R Z5331 u84 84),(R u120 (R u96 Z1242 96) 120),(R u120 (R u96 Z1242 96) 120)⟩,⟨Z2435,(R Z6820 u94 94),Z2435,Z2435⟩,Z3671⟩,⟨⟨(R Z589 u28 28),(R (R Z4937 u76 76) u84 84),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u96 (R u92 Z1657 92) 96),(R Z5482 u102 102),(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨(R u120 Z2660 120),Z6975,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3882⟩,⟨⟨(R Z985 u84 84),(R Z5067 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1996,(R (R Z5729 u102 102) u124 124),Z1996,Z1996⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7320 u16 16),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4674,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1163,(R Z5219 u124 124),Z1163,Z1163⟩,⟨(R u43 Z2249 43),Z6476,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3464,Z7575,Z3464,Z3464⟩⟩,⟨⟨Z357,Z4825,Z357,Z357⟩,⟨(R u92 (R u90 Z1348 90) 92),(R Z5367 u84 84),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u113 Z2508 113),Z6872,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3722⟩,⟨⟨(R Z693 u16 16),(R Z4959 u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1780 u102 102),(R Z5525 u91 91),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2757 u56 56),Z7012,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4006⟩,⟨⟨Z1064,(R (R Z5090 u78 78) u91 91),Z1064,Z1064⟩,⟨Z2047,(R Z5817 u102 102),Z2047,Z2047⟩,⟨(R u64 Z3069 64),(R Z7383 u16 16),(R u64 Z3069 64),(R u64 Z3069 64)⟩,(R Z4270 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4378,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1100,(R (R Z5132 u78 78) u91 91),Z1100,Z1100⟩,⟨(R u120 Z2095 120),Z6005,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u64 Z3213 64),Z7428,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4752 u78 78) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1189,Z5267,Z1189,Z1189⟩,⟨(R u109 Z2316 109),Z6736,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3525,(R Z7653 u94 94),Z3525,Z3525⟩⟩,⟨⟨Z392,Z4889,Z392,Z392⟩,⟨Z1518,(R Z5419 u91 91),Z1518,Z1518⟩,⟨(R u49 Z2531 49),Z6933,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3800⟩,⟨⟨(R u96 Z823 96),(R Z5006 u76 76),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z1869,Z5576,Z1869,Z1869⟩,⟨(R u120 Z2823 120),(R Z7176 u16 16),(R u120 Z2823 120),(R u120 Z2823 120)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4504 u91 91) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1122,(R (R Z5167 u78 78) u102 102),Z1122,Z1122⟩,⟨Z2206,Z6072,Z2206,Z2206⟩,⟨Z3327,Z7463,Z3327,Z3327⟩⟩,⟨⟨(R Z296 u102 102),(R Z4781 u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1222 u32 32),(R Z5313 u84 84),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u45 Z2338 45),Z6788,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3609,(R Z7771 u94 94),Z3609,Z3609⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z4918 u76 76) u78 78) u124 124),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1594 u32 32),Z5455,(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u49 Z2588 49),Z6956,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3858⟩,⟨⟨(R u90 Z926 90),(R Z5042 u76 76),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u45 Z1892 45),(R (R Z5690 u91 91) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R u120 Z2890 120) u128 128),(R Z7300 u16 16),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩,(R (R Z4160 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4620,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1149,(R Z5197 u84 84),Z1149,Z1149⟩,⟨(R u107 Z2236 107),(R Z6316 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3433,(R Z7533 u94 94),Z3433,Z3433⟩⟩,⟨⟨Z340,Z4807,Z340,Z340⟩,⟨(R Z1275 u26 26),(R Z5335 u84 84),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2482 u128 128),Z6833,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3680⟩,⟨⟨(R u45 Z622 45),(R (R Z4943 u76 76) u84 84),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5488,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2682 49),Z6979,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3886⟩,⟨⟨Z992,(R (R Z5073 u78 78) u84 84),Z992,Z992⟩,⟨Z2012,(R Z5740 u124 124),Z2012,Z2012⟩,⟨(R u126 Z2989 126),(R Z7328 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩,Z4230⟩⟩,⟨⟨⟨Z158,(R Z4700 u124 124),Z158,Z158⟩,⟨Z1167,Z5229,Z1167,Z1167⟩,⟨(R u107 Z2269 107),Z6608,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3489,Z7584,Z3489,Z3489⟩⟩,⟨⟨Z365,(R (R Z4846 u91 91) u124 124),Z365,Z365⟩,⟨Z1371,(R (R Z5382 u84 84) u102 102),Z1371,Z1371⟩,⟨(R u113 Z2513 113),(R Z6892 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3737⟩,⟨⟨Z724,(R Z4965 u76 76),Z724,Z724⟩,⟨Z1807,Z5533,Z1807,Z1807⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z7056 u16 16),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩,Z4026⟩,⟨⟨Z1070,(R Z5095 u78 78),Z1070,Z1070⟩,⟨Z2051,(R (R Z5825 u102 102) u124 124),Z2051,Z2051⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7400,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩,(R (R Z4304 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4401,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1104,(R Z5139 u78 78),Z1104,Z1104⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6010,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3258 u128 128),Z7432,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4759 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1193,(R Z5286 u102 102),Z1193,Z1193⟩,⟨(R u109 Z2323 109),Z6752,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3553,(R Z7657 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z400,Z4897,Z400,Z400⟩,⟨(R (R (R Z1545 u26 26) u32 32) u62 62),Z5425,(R (R (R Z1545 u26 26) u32 32) u62 62),(R (R (R Z1545 u26 26) u32 32) u62 62)⟩,⟨(R u113 Z2551 113),Z6938,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3818⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5023 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1877,(R Z5657 u91 91),Z1877,Z1877⟩,⟨(R u120 Z2867 120),Z7190,(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4522 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,(R Z5173 u78 78),Z1128,Z1128⟩,⟨(R u43 Z2218 43),(R Z6234 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3357,(R Z7492 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z300,(R (R Z4787 u84 84) u91 91),Z300,Z300⟩,⟨(R (R Z1226 u32 32) u56 56),(R (R Z5319 u84 84) u102 102),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6797 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3635,(R Z7778 u94 94),Z3635,Z3635⟩⟩,⟨⟨(R u43 Z530 43),(R Z4923 u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u96 Z1606 96),(R Z5461 u124 124),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2605 113),Z6963,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3862⟩,⟨⟨Z957,(R Z5050 u76 76),Z957,Z957⟩,⟨Z1955,(R Z5697 u91 91),Z1955,Z1955⟩,⟨(R u49 Z2902 49),(R Z7307 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z4638 u102 102) u124 124),Z87,Z87⟩,⟨Z1153,(R Z5207 u84 84),Z1153,Z1153⟩,⟨(R u107 Z2241 107),Z6336,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3439,(R Z7537 u94 94),Z3439,Z3439⟩⟩,⟨⟨Z348,(R Z4814 u91 91),Z348,Z348⟩,⟨(R u90 Z1287 90),(R (R Z5354 u84 84) u91 91),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u49 Z2491 49),(R Z6851 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3707⟩,⟨⟨(R u45 Z634 45),(R (R Z4947 u76 76) u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5494,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2700 49),(R Z7001 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩,(R Z3980 u78 78)⟩,⟨⟨Z999,(R (R Z5079 u78 78) u84 84),Z999,Z999⟩,⟨Z2020,(R Z5790 u102 102),Z2020,Z2020⟩,⟨(R u43 Z3005 43),(R Z7340 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R Z4244 u124 124)⟩⟩,⟨⟨⟨Z164,(R (R Z4735 u76 76) u84 84),Z164,Z164⟩,⟨Z1177,(R Z5247 u91 91),Z1177,Z1177⟩,⟨(R u45 Z2298 45),(R Z6715 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3496,(R Z7600 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R Z375 u16 16),(R Z4856 u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1467,(R (R Z5387 u84 84) u124 124),Z1467,Z1467⟩,⟨(R u113 Z2518 113),Z6902,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3759⟩,⟨⟨(R Z749 u16 16),(R Z4973 u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1838,(R Z5539 u124 124),Z1838,Z1838⟩,⟨(R Z2809 u56 56),Z7070,(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z4048⟩,⟨⟨Z1078,(R Z5101 u78 78),Z1078,Z1078⟩,⟨Z2058,(R Z5844 u124 124),Z2058,Z2058⟩,⟨(R u109 Z3143 109),Z7412,(R u109 Z3143 109),(R u109 Z3143 109)⟩,Z4328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4350,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1093,(R Z5109 u78 78),Z1093,Z1093⟩,⟨Z2080,(R Z5867 u124 124),Z2080,Z2080⟩,⟨(R (R u126 Z3205 126) u128 128),Z7418,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4743 u76 76) u102 102),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1182,(R (R Z5255 u91 91) u124 124),Z1182,Z1182⟩,⟨(R u45 Z2309 45),(R Z6722 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3506,Z7608,Z3506,Z3506⟩⟩,⟨⟨Z381,Z4875,Z381,Z381⟩,⟨Z1477,(R (R Z5396 u84 84) u102 102),Z1477,Z1477⟩,⟨(R u49 Z2524 49),(R Z6919 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3764⟩,⟨⟨Z773,(R (R (R Z4994 u76 76) u91 91) u102 102),Z773,Z773⟩,⟨Z1853,(R Z5561 u102 102),Z1853,Z1853⟩,⟨(R u120 Z2816 120),Z7112,(R u120 Z2816 120),(R u120 Z2816 120)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4470 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1109,(R Z5147 u78 78),Z1109,Z1109⟩,⟨Z2176,Z6044,Z2176,Z2176⟩,⟨(R u64 Z3270 64),(R Z7453 u94 94),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z263,(R (R Z4765 u78 78) u124 124),Z263,Z263⟩,⟨Z1198,Z5293,Z1198,Z1198⟩,⟨(R u109 Z2328 109),(R Z6772 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3574,Z7667,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4907 u76 76) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1586,(R Z5445 u91 91),Z1586,Z1586⟩,⟨(R u113 Z2556 113),Z6943,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3825⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5031 u76 76) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1883,(R (R Z5677 u91 91) u124 124),Z1883,Z1883⟩,⟨(R u120 Z2876 120),(R Z7218 u94 94),(R u120 Z2876 120),(R u120 Z2876 120)⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4544 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,(R Z5182 u78 78),Z1140,Z1140⟩,⟨(R u107 Z2227 107),(R Z6261 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3394,Z7505,Z3394,Z3394⟩⟩,⟨⟨Z323,(R (R Z4796 u84 84) u124 124),Z323,Z323⟩,⟨(R u120 (R u96 Z1236 96) 120),(R Z5326 u84 84),(R u120 (R u96 Z1236 96) 120),(R u120 (R u96 Z1236 96) 120)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6809 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3653,(R Z7791 u94 94),Z3653,Z3653⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4932 u76 76),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1618,(R Z5478 u124 124),Z1618,Z1618⟩,⟨Z2648,Z6969,Z2648,Z2648⟩,Z3875⟩,⟨⟨Z981,(R Z5062 u78 78),Z981,Z981⟩,⟨Z1965,Z5724,Z1965,Z1965⟩,⟨Z2949,(R Z7315 u16 16),Z2949,Z2949⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4656,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1159,Z5215,Z1159,Z1159⟩,⟨(R u43 Z2246 43),(R Z6458 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3460,Z7572,Z3460,Z3460⟩⟩,⟨⟨Z353,Z4820,Z353,Z353⟩,⟨(R u90 Z1341 90),(R Z5364 u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u49 Z2505 49),Z6869,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3716⟩,⟨⟨(R u109 Z664 109),(R Z4955 u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1756,(R Z5507 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2726 113),(R Z7006 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3992⟩,⟨⟨(R Z1010 u28 28),(R (R (R Z5085 u78 78) u84 84) u124 124),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z2043,(R Z5804 u124 124),Z2043,Z2043⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R Z7367 u16 16) u94 94),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩,(R Z4258 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4366,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1097,(R (R Z5129 u78 78) u91 91),Z1097,Z1097⟩,⟨(R u120 Z2085 120),Z5981,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R Z7425 u94 94),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4748 u76 76) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1186,Z5262,Z1186,Z1186⟩,⟨(R u109 Z2313 109),Z6726,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3521,Z7638,Z3521,Z3521⟩⟩,⟨⟨Z387,(R Z4882 u102 102),Z387,Z387⟩,⟨(R Z1515 u94 94),(R Z5407 u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2528 49),(R Z6928 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3794⟩,⟨⟨(R u96 Z811 96),(R (R Z5001 u76 76) u91 91),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1862,Z5567,Z1862,Z1862⟩,⟨(R u120 Z2820 120),(R Z7142 u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R Z4088 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4492 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1113,(R (R Z5162 u78 78) u124 124),Z1113,Z1113⟩,⟨Z2202,(R Z6066 u94 94),Z2202,Z2202⟩,⟨Z3318,(R Z7457 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z272,(R Z4772 u91 91),Z272,Z272⟩,⟨Z1204,Z5302,Z1204,Z1204⟩,⟨(R u45 Z2333 45),Z6781,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3598,(R Z7700 u94 94),Z3598,Z3598⟩⟩,⟨⟨Z477,(R (R Z4914 u76 76) u78 78),Z477,Z477⟩,⟨Z1590,(R Z5449 u91 91),Z1590,Z1590⟩,⟨(R u49 Z2576 49),(R Z6950 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3847⟩,⟨⟨Z906,(R Z5037 u76 76),Z906,Z906⟩,⟨Z1888,(R (R (R Z5684 u91 91) u102 102) u124 124),Z1888,Z1888⟩,⟨(R u120 Z2885 120),(R Z7294 u16 16),(R u120 Z2885 120),(R u120 Z2885 120)⟩,(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4600,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1146 u94 94),(R Z5193 u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u107 Z2233 107),Z6302,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3417,Z7517,Z3417,Z3417⟩⟩,⟨⟨Z334,Z4802,Z334,Z334⟩,⟨(R u120 Z1243 120),(R (R Z5332 u84 84) u102 102),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R Z2457 u16 16),Z6821,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3672⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4938 u76 76) u84 84),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u96 Z1659 96),(R Z5483 u102 102),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R u120 Z2666 120),Z6976,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3883⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z5068 u78 78),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2003,(R Z5731 u102 102),Z2003,Z2003⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7321 u16 16),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4676,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1164,Z5221,Z1164,Z1164⟩,⟨(R u43 Z2250 43),Z6480,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3465,Z7576,Z3465,Z3465⟩⟩,⟨⟨Z359,(R Z4838 u91 91),Z359,Z359⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z5368 u84 84),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u113 Z2509 113),(R Z6885 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3724⟩,⟨⟨(R Z694 u16 16),(R Z4960 u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1782 u102 102),(R Z5527 u91 91),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u126 (R u120 Z2762 120) 126),Z7014,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,Z4008⟩,⟨⟨Z1065,(R Z5091 u78 78),Z1065,Z1065⟩,⟨Z2048,(R (R Z5820 u102 102) u124 124),Z2048,Z2048⟩,⟨(R Z3076 u28 28),(R Z7386 u16 16),(R Z3076 u28 28),(R Z3076 u28 28)⟩,(R Z4272 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4380,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1101,(R (R Z5133 u78 78) u91 91),Z1101,Z1101⟩,⟨(R Z2097 u102 102),Z6006,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u64 Z3220 64),Z7429,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4753 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1190,Z5279,Z1190,Z1190⟩,⟨(R u109 Z2317 109),(R Z6739 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3545,(R Z7654 u94 94),Z3545,Z3545⟩⟩,⟨⟨Z393,(R Z4891 u124 124),Z393,Z393⟩,⟨Z1527,Z5422,Z1527,Z1527⟩,⟨(R u49 Z2532 49),Z6934,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3810⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z5007 u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1873,(R Z5578 u124 124),Z1873,Z1873⟩,⟨Z2828,(R (R Z7179 u16 16) u94 94),Z2828,Z2828⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4510 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1124,(R (R (R Z5169 u78 78) u102 102) u124 124),Z1124,Z1124⟩,⟨(R u43 Z2212 43),Z6117,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3339,Z7464,Z3339,Z3339⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4783,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1223 u32 32) u56 56),(R (R Z5315 u84 84) u91 91),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨(R u109 Z2356 109),Z6793,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3613,(R Z7772 u94 94),Z3613,Z3613⟩⟩,⟨⟨Z512,(R (R Z4920 u76 76) u78 78),Z512,Z512⟩,⟨(R u96 Z1600 96),(R Z5456 u102 102),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2602 113),Z6959,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3859⟩,⟨⟨(R Z932 u84 84),(R (R Z5044 u76 76) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1930 109),(R Z5692 u91 91),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z7301 u16 16),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩,(R Z4161 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4622 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1150,(R Z5199 u84 84),Z1150,Z1150⟩,⟨(R u107 Z2237 107),Z6320,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3434,(R Z7534 u94 94),Z3434,Z3434⟩⟩,⟨⟨Z343,Z4808,Z343,Z343⟩,⟨(R Z1276 u26 26),(R (R Z5337 u84 84) u124 124),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2484 u128 128),Z6834,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3683⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4944 u76 76) u84 84) u102 102),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5489,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2688 49),Z6980,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3887⟩,⟨⟨Z993,(R (R Z5074 u78 78) u84 84),Z993,Z993⟩,⟨Z2015,Z5742,Z2015,Z2015⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z7329 u16 16),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩,Z4232⟩⟩,⟨⟨⟨Z159,Z4708,Z159,Z159⟩,⟨Z1168,Z5230,Z1168,Z1168⟩,⟨(R u107 Z2270 107),Z6616,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3491,(R Z7597 u94 94),Z3491,Z3491⟩⟩,⟨⟨Z366,(R Z4848 u91 91),Z366,Z366⟩,⟨(R Z1383 u28 28),(R Z5383 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2515 113),Z6895,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3741⟩,⟨⟨(R Z746 u16 16),(R Z4968 u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1815 107),(R Z5534 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u126 Z2778 126),(R (R Z7059 u16 16) u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z4028⟩,⟨⟨Z1072,(R Z5096 u78 78),Z1072,Z1072⟩,⟨Z2053,(R Z5827 u102 102),Z2053,Z2053⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7402 u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩,(R Z4312 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4403,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1105,(R (R Z5140 u78 78) u102 102),Z1105,Z1105⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6012,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3260 u128 128),(R Z7435 u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4760 u78 78) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1194,(R Z5287 u102 102),Z1194,Z1194⟩,⟨(R u109 Z2324 109),Z6758,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3555,(R Z7658 u94 94),Z3555,Z3555⟩⟩,⟨⟨Z402,(R Z4902 u124 124),Z402,Z402⟩,⟨Z1572,Z5426,Z1572,Z1572⟩,⟨(R u113 Z2552 113),Z6939,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3820⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5024 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,(R Z5658 u91 91),Z1879,Z1879⟩,⟨(R u120 Z2869 120),Z7197,(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4524 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1131,(R (R Z5175 u78 78) u124 124),Z1131,Z1131⟩,⟨(R u43 Z2223 43),(R Z6236 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3375,Z7493,Z3375,Z3375⟩⟩,⟨⟨Z308,(R (R Z4791 u84 84) u102 102),Z308,Z308⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z5320 u84 84),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6798,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3637,(R Z7782 u94 94),Z3637,Z3637⟩⟩,⟨⟨(R u43 Z531 43),(R Z4926 u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u96 Z1607 96),Z5463,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2614 113),Z6964,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3863⟩,⟨⟨Z958,(R (R Z5057 u78 78) u84 84),Z958,Z958⟩,⟨Z1956,(R (R Z5699 u91 91) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2921 113),(R Z7308 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4640 u102 102) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1154,Z5208,Z1154,Z1154⟩,⟨Z2242,Z6356,Z2242,Z2242⟩,⟨Z3451,Z7567,Z3451,Z3451⟩⟩,⟨⟨Z349,Z4815,Z349,Z349⟩,⟨(R Z1306 u91 91),(R (R (R Z5355 u84 84) u91 91) u102 102),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u49 Z2492 49),(R Z6852 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3708⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4949 u76 76) u84 84) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1731,(R Z5496 u124 124),Z1731,Z1731⟩,⟨(R u113 Z2708 113),(R Z7002 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3984⟩,⟨⟨Z1001,(R (R (R Z5080 u78 78) u84 84) u102 102),Z1001,Z1001⟩,⟨Z2021,(R (R Z5793 u102 102) u124 124),Z2021,Z2021⟩,⟨(R u43 Z3009 43),(R (R Z7363 u16 16) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩,Z4250⟩⟩,⟨⟨⟨Z165,(R Z4736 u76 76),Z165,Z165⟩,⟨Z1178,(R Z5249 u91 91),Z1178,Z1178⟩,⟨(R u45 Z2299 45),Z6716,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3498,(R Z7601 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R Z377 u16 16),Z4858,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1468,(R Z5389 u84 84),Z1468,Z1468⟩,⟨(R u113 Z2520 113),Z6904,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3760⟩,⟨⟨Z750,(R Z4974 u76 76),Z750,Z750⟩,⟨Z1840,Z5541,Z1840,Z1840⟩,⟨(R Z2810 u56 56),(R Z7073 u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R (R Z4052 u76 76) u78 78)⟩,⟨⟨Z1082,(R Z5104 u78 78),Z1082,Z1082⟩,⟨Z2060,(R Z5851 u124 124),Z2060,Z2060⟩,⟨(R u109 Z3145 109),(R Z7414 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩,(R Z4338 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4352,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1094,(R Z5110 u78 78),Z1094,Z1094⟩,⟨(R u120 Z2081 120),Z5970,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),Z7419,(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4744 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1183,(R Z5257 u91 91),Z1183,Z1183⟩,⟨(R u45 Z2310 45),Z6723,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3514,(R Z7634 u94 94),Z3514,Z3514⟩⟩,⟨⟨Z383,(R Z4877 u102 102),Z383,Z383⟩,⟨Z1503,(R Z5402 u84 84),Z1503,Z1503⟩,⟨(R u49 Z2525 49),(R Z6920 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3769⟩,⟨⟨Z774,(R (R Z4995 u76 76) u91 91),Z774,Z774⟩,⟨Z1856,(R (R Z5563 u102 102) u124 124),Z1856,Z1856⟩,⟨(R u120 Z2817 120),(R Z7139 u94 94),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4472 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1110,(R Z5158 u78 78),Z1110,Z1110⟩,⟨Z2177,Z6054,Z2177,Z2177⟩,⟨(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R Z7454 u94 94),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨Z266,(R Z4767 u78 78),Z266,Z266⟩,⟨Z1199,(R Z5295 u124 124),Z1199,Z1199⟩,⟨Z2329,(R Z6773 u16 16),Z2329,Z2329⟩,⟨Z3575,Z7668,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4910 u76 76) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1587,(R (R Z5446 u91 91) u102 102),Z1587,Z1587⟩,⟨(R u113 Z2557 113),Z6944,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3830⟩,⟨⟨Z883,(R (R (R Z5033 u76 76) u102 102) u124 124),Z883,Z883⟩,⟨Z1884,(R Z5679 u91 91),Z1884,Z1884⟩,⟨(R u120 Z2878 120),(R Z7229 u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩,(R Z4136 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4552,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1142 u94 94),(R (R Z5184 u78 78) u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u107 Z2228 107),(R Z6264 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3395,Z7507,Z3395,Z3395⟩⟩,⟨⟨Z329,(R Z4798 u84 84),Z329,Z329⟩,⟨(R u120 Z1237 120),(R (R Z5328 u84 84) u91 91),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6810,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3654,Z7835,Z3654,Z3654⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4934 u76 76) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1624 u91 91),Z5480,(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨(R Z2651 u56 56),(R Z6973 u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3880⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R Z5064 u78 78),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1967,(R Z5725 u102 102),Z1967,Z1967⟩,⟨Z2960,(R Z7317 u16 16),Z2960,Z2960⟩,(R Z4206 u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4664 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1160,Z5216,Z1160,Z1160⟩,⟨(R u43 Z2247 43),(R Z6460 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3462,Z7573,Z3462,Z3462⟩⟩,⟨⟨Z354,Z4821,Z354,Z354⟩,⟨(R u90 Z1342 90),(R (R Z5365 u84 84) u102 102),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u113 Z2506 113),Z6870,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3719⟩,⟨⟨(R Z665 u78 78),(R Z4957 u76 76),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1778 u102 102),(R Z5521 u91 91),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2734,(R Z7007 u94 94),Z2734,Z2734⟩,Z3996⟩,⟨⟨Z1044,(R (R Z5087 u78 78) u84 84),Z1044,Z1044⟩,⟨Z2044,Z5806,Z2044,Z2044⟩,⟨(R u64 Z3057 64),(R (R Z7368 u16 16) u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩,(R (R Z4266 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4368,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1098,(R (R (R Z5130 u78 78) u91 91) u102 102),Z1098,Z1098⟩,⟨(R u120 Z2092 120),Z5984,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7426,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4750 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1187,Z5263,Z1187,Z1187⟩,⟨(R u109 Z2314 109),Z6728,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3522,Z7639,Z3522,Z3522⟩⟩,⟨⟨Z388,Z4883,Z388,Z388⟩,⟨(R Z1516 u94 94),(R (R Z5409 u84 84) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2529 49),(R Z6930 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3795⟩,⟨⟨Z812,(R Z5003 u76 76),Z812,Z812⟩,⟨Z1863,Z5572,Z1863,Z1863⟩,⟨(R u120 Z2821 120),(R Z7173 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩,(R (R Z4092 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4496 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R Z5164 u78 78),Z1114,Z1114⟩,⟨Z2203,(R Z6068 u94 94),Z2203,Z2203⟩,⟨Z3322,(R Z7458 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z294 u78 78),Z4773,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1207,Z5306,Z1207,Z1207⟩,⟨(R u45 Z2334 45),(R Z6784 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3601,Z7707,Z3601,Z3601⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4915 u76 76) u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1591,(R (R Z5451 u91 91) u124 124),Z1591,Z1591⟩,⟨(R u49 Z2579 49),Z6954,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3848⟩,⟨⟨(R Z907 u26 26),(R (R Z5039 u76 76) u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1889,(R (R Z5686 u91 91) u102 102),Z1889,Z1889⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z7295 u16 16),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4604,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1147 u94 94),(R Z5194 u84 84),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u107 Z2234 107),Z6304,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3418,(R Z7531 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z335,Z4804,Z335,Z335⟩,⟨(R u120 (R u96 Z1247 96) 120),(R Z5333 u84 84),(R u120 (R u96 Z1247 96) 120),(R u120 (R u96 Z1247 96) 120)⟩,⟨Z2474,Z6823,Z2474,Z2474⟩,Z3674⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z4940 u76 76) u84 84) u91 91),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u96 (R u92 Z1668 92) 96),(R (R Z5485 u102 102) u124 124),(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6977,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3884⟩,⟨⟨(R Z988 u91 91),(R (R Z5070 u78 78) u124 124),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2006,Z5732,Z2006,Z2006⟩,⟨(R u126 Z2978 126),(R (R Z7323 u16 16) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩,(R Z4224 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4684 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1165,(R Z5223 u91 91),Z1165,Z1165⟩,⟨(R u43 Z2251 43),(R Z6572 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3467,(R Z7579 u94 94),Z3467,Z3467⟩⟩,⟨⟨Z360,(R (R Z4841 u91 91) u102 102),Z360,Z360⟩,⟨(R u90 Z1353 90),(R (R Z5370 u84 84) u124 124),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u113 Z2511 113),Z6887,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3733⟩,⟨⟨(R Z695 u16 16),(R Z4961 u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1784,(R (R Z5529 u91 91) u124 124),Z1784,Z1784⟩,⟨(R u126 (R u120 Z2771 120) 126),Z7024,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,Z4016⟩,⟨⟨Z1067,(R Z5093 u78 78),Z1067,Z1067⟩,⟨Z2049,(R Z5822 u102 102),Z2049,Z2049⟩,⟨Z3105,Z7398,Z3105,Z3105⟩,(R Z4288 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4392 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1102,(R (R (R Z5135 u78 78) u91 91) u124 124),Z1102,Z1102⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6007,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3237,Z7430,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z227 65),(R Z4754 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1191,Z5280,Z1191,Z1191⟩,⟨(R u109 Z2320 109),Z6742,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3546,(R Z7655 u94 94),Z3546,Z3546⟩⟩,⟨⟨Z394,Z4893,Z394,Z394⟩,⟨(R (R Z1540 u26 26) u32 32),(R Z5423 u102 102),(R (R Z1540 u26 26) u32 32),(R (R Z1540 u26 26) u32 32)⟩,⟨(R u113 Z2549 113),Z6935,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3813⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5009 u76 76) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1875,Z5580,Z1875,Z1875⟩,⟨Z2833,(R Z7180 u16 16),Z2833,Z2833⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4512 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,(R (R Z5171 u78 78) u102 102),Z1125,Z1125⟩,⟨(R u43 Z2214 43),Z6121,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3351,Z7477,Z3351,Z3351⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4784 u84 84),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1224 u56 56),(R Z5316 u84 84),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6794,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3620,(R Z7773 u94 94),Z3620,Z3620⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4921 u76 76) u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u96 Z1601 96),Z5458,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2603 113),Z6960,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3860⟩,⟨⟨Z936,(R Z5046 u76 76),Z936,Z936⟩,⟨(R u109 Z1931 109),(R Z5693 u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z7303 u16 16),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4628 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1151,(R Z5202 u84 84),Z1151,Z1151⟩,⟨(R u107 Z2238 107),Z6330,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3436,(R Z7535 u94 94),Z3436,Z3436⟩⟩,⟨⟨Z346,(R Z4810 u124 124),Z346,Z346⟩,⟨(R Z1279 u26 26),(R Z5339 u84 84),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2485 u128 128),(R Z6848 u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3684⟩,⟨⟨(R u45 Z631 45),(R (R Z4945 u76 76) u84 84),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5491 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2693 49),(R Z6983 u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3892⟩,⟨⟨Z995,(R (R (R Z5076 u78 78) u84 84) u91 91),Z995,Z995⟩,⟨Z2017,Z5746,Z2017,Z2017⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z7330 u16 16),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩,Z4236⟩⟩,⟨⟨⟨Z160,(R Z4728 u124 124),Z160,Z160⟩,⟨Z1175,(R Z5232 u124 124),Z1175,Z1175⟩,⟨(R u107 Z2273 107),Z6620,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3493,(R Z7598 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z369,(R Z4851 u102 102),Z369,Z369⟩,⟨(R Z1385 u28 28),(R Z5384 u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2516 113),Z6898,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3756⟩,⟨⟨(R Z747 u16 16),(R Z4970 u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1827 107),Z5536,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2787,(R Z7065 u16 16),Z2787,Z2787⟩,Z4032⟩,⟨⟨Z1076,(R Z5097 u78 78),Z1076,Z1076⟩,⟨Z2054,(R (R Z5836 u102 102) u124 124),Z2054,Z2054⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7406,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩,(R Z4324 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4404,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1106,(R Z5142 u78 78),Z1106,Z1106⟩,⟨Z2155,Z6029,Z2155,Z2155⟩,⟨(R Z3261 u128 128),Z7436,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z247,(R Z4761 u78 78),Z247,Z247⟩,⟨Z1195,(R (R Z5289 u102 102) u124 124),Z1195,Z1195⟩,⟨(R u109 Z2325 109),Z6759,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3557,Z7660,Z3557,Z3557⟩⟩,⟨⟨Z403,(R (R Z4904 u76 76) u78 78),Z403,Z403⟩,⟨Z1583,(R Z5428 u124 124),Z1583,Z1583⟩,⟨(R u113 Z2553 113),Z6940,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3821⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5026 u76 76) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1880,(R (R Z5660 u91 91) u124 124),Z1880,Z1880⟩,⟨(R u120 Z2870 120),Z7203,(R u120 Z2870 120),(R u120 Z2870 120)⟩,(R (R Z4126 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4528,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1133,(R Z5177 u78 78),Z1133,Z1133⟩,⟨(R u43 Z2224 43),(R Z6240 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3384,Z7501,Z3384,Z3384⟩⟩,⟨⟨Z309,(R Z4792 u84 84),Z309,Z309⟩,⟨(R u96 Z1229 96),(R Z5321 u84 84),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6800,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3639,(R Z7783 u94 94),Z3639,Z3639⟩⟩,⟨⟨(R u107 Z551 107),(R Z4928 u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 Z1608 96),(R Z5473 u102 102),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2616 113),Z6965,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3864⟩,⟨⟨Z959,(R Z5058 u78 78),Z959,Z959⟩,⟨Z1959,(R Z5701 u91 91),Z1959,Z1959⟩,⟨(R u113 Z2934 113),(R (R Z7311 u16 16) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4180 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4646 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1155,(R Z5210 u91 91),Z1155,Z1155⟩,⟨(R u43 Z2243 43),Z6372,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3452,(R Z7569 u94 94),Z3452,Z3452⟩⟩,⟨⟨Z350,Z4817,Z350,Z350⟩,⟨(R u92 (R u90 Z1335 90) 92),(R (R Z5358 u84 84) u91 91),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u49 Z2495 49),(R Z6853 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3710⟩,⟨⟨(R u109 Z659 109),(R (R Z4951 u76 76) u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1742,Z5498,Z1742,Z1742⟩,⟨(R u113 Z2714 113),(R Z7003 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z3986 u84 84)⟩,⟨⟨Z1002,(R (R Z5081 u78 78) u84 84),Z1002,Z1002⟩,⟨Z2022,(R Z5795 u102 102),Z2022,Z2022⟩,⟨(R u43 Z3018 43),(R (R Z7364 u16 16) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩,Z4252⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4737 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1179,(R (R Z5250 u91 91) u102 102),Z1179,Z1179⟩,⟨(R u45 Z2306 45),Z6717,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3500,(R Z7602 u94 94),Z3500,Z3500⟩⟩,⟨⟨(R Z378 u16 16),(R Z4868 u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1471,(R (R Z5391 u84 84) u102 102),Z1471,Z1471⟩,⟨(R u113 Z2521 113),Z6905,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3761⟩,⟨⟨Z755,(R (R Z4976 u76 76) u124 124),Z755,Z755⟩,⟨Z1847,Z5553,Z1847,Z1847⟩,⟨(R Z2811 u56 56),(R Z7086 u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩,(R Z4056 u76 76)⟩,⟨⟨Z1089,(R Z5106 u78 78),Z1089,Z1089⟩,⟨Z2062,(R Z5854 u124 124),Z2062,Z2062⟩,⟨(R u109 Z3147 109),Z7415,(R u109 Z3147 109),(R u109 Z3147 109)⟩,(R Z4340 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24200 ok24200)
