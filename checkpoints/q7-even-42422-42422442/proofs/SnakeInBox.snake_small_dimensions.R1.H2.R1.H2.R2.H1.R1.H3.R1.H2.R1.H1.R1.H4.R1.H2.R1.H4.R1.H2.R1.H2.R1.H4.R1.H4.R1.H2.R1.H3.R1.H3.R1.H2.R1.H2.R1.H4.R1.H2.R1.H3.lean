import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s25827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870333587488792) (lf 57349) (lf 57349)) (node (lf 1044931881915957384) (lf 6862972508620426952734) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15503843527) (lf 129756532932664) (lf 15503843527) (lf 15503843527)) (node (lf 8657952873) (lf 1098975077108449316) (lf 8657952873) (lf 8657952873))) (node (node (lf 900812293645844612) (lf 900827140743299136) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 63225878470707) (lf 7379535391378320605224) (lf 63225878470707) (lf 63225878470707)) (node (lf 663631) (lf 1062946278210371592) (lf 663631) (lf 663631)) (node (lf 113643749955258445145505848) (lf 1098971775351849002) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 117110136316053) (lf 9371729699350954491928) (lf 117110136316053) (lf 117110136316053)) (node (lf 66524279136297) (lf 7379562419573154644020) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056347) (lf 792727002301153292) (lf 2056347) (lf 2056347)) (node (lf 17249067201) (lf 9002947961154144174142) (lf 17249067201) (lf 17249067201))) (node (node (lf 319523) (lf 864786790262095900) (lf 319523) (lf 319523)) (node (lf 34638576148511) (lf 9372062998708729348180) (lf 34638576148511) (lf 34638576148511)) (node (lf 16040911047) (lf 1098975075632054286) (lf 16040911047) (lf 16040911047)) (lf 3359055))) (node (node (node (lf 1335443) (lf 109964249595932) (lf 1335443) (lf 1335443)) (node (lf 7315218445) (lf 9150404802561591132190) (lf 7315218445) (lf 7315218445)) (node (lf 128106595147913) (lf 792710509358055432) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224480056519836713138) (lf 9003056033251550101540) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9463480452) (lf 1117005970372755534) (lf 9463480452) (lf 9463480452)) (node (lf 31339638579237) (lf 9298275998224501112872) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098997070630109380) (lf 9002947931467330224136) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114816747) (lf 9445795908718429044778) (lf 17114816747) (lf 17114816747))) (node (node (lf 12282159251) (lf 9297996766251510611992) (lf 12282159251) (lf 12282159251)) (node (lf 4228341811) (lf 9150422830154240180278) (lf 4228341811) (lf 4228341811)) (node (lf 942147) (lf 1062946278478807052) (lf 942147) (lf 942147)) (node (lf 3293449) (lf 9003083092232709718120) (lf 3293449) (lf 3293449))) (node (node (lf 1026913085091496068) (lf 837769590141796380) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691372703) (lf 950363984375562252) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108474212521) (lf 9445831922122285285390) (lf 128108474212521) (lf 128108474212521)) (lf 3162467))) (node (node (node (lf 10000375941) (lf 927848736225869854) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 9150485867354883948574) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15906513099) (lf 8781289765007005958152) (lf 15906513099) (lf 15906513099)) (node (lf 136905641074869) (lf 8707664934791293583398) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 927837191354310794) (lf 954846689523630104) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 134702322573461) (lf 7084387489496965791790) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023635) (lf 7010402336126691033100) (lf 2023635) (lf 2023635)) (node (lf 140754468946156) (lf 1071971072335528016) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 118757524684936) (lf 9150539907251877609496) (lf 118757524684936) (lf 118757524684936)) (node (lf 4362559541) (lf 9298023806540972556346) (lf 4362559541) (lf 4362559541)) (node (lf 1597603) (lf 8781505939988143390732) (lf 1597603) (lf 1597603)) (lf 3227943)) (node (node (lf 127005875364007) (lf 954868679756480540) (lf 127005875364007) (lf 127005875364007)) (node (lf 9371810785588751548574) (lf 116010289233956) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16040943819) (lf 9002812830075578630164) (lf 16040943819) (lf 16040943819)) (lf 3309941))) (node (node (node (lf 11208417415) (lf 1135006073083625524) (lf 11208417415) (lf 11208417415)) (node (lf 131404458746027) (lf 7084333443002902364200) (lf 131404458746027) (lf 131404458746027)) (node (lf 100949364644900102929465414) (lf 8707610875103090622472) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712130791) (lf 96768432209962) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 6862945483724127797272) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 9371846805035894243374) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368537) (lf 7010501415318493364236) (lf 14564368537) (lf 14564368537)) (node (lf 1153061709118554302) (lf 1062953972912341048) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 105014031999119) (lf 1134993975837704220) (lf 105014031999119) (lf 105014031999119)) (node (lf 1024053) (lf 9298086860234290741312) (lf 1024053) (lf 1024053)) (node (lf 16443613413) (lf 9445831921022773657612) (lf 16443613413) (lf 16443613413)) (lf 3211577)) (node (node (lf 57727112224777) (lf 1135043453861691420) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 950373881993625642) (lf 1663171) (lf 1663171)) (node (lf 69826438094895) (lf 8707610890496253411364) (lf 69826438094895) (lf 69826438094895)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 89620801110044) (lf 1106053) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 7822203200455068467230) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1646665) (lf 1071972722542493758) (lf 1646665) (lf 1646665)) (node (lf 8657903697) (lf 936838887815708708) (lf 8657903697) (lf 8657903697))) (node (node (lf 2885804043) (lf 954870336271843392) (lf 2885804043) (lf 2885804043)) (node (lf 102816619602099) (lf 7600923341861002149928) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448521) (lf 936823494652919816) (lf 14027448521) (lf 14027448521)) (node (lf 1121531563521933528) (lf 8560145027595900534826) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 954862087250813074) (lf 9150395792063801491480) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 66524279119913) (lf 9298023803242437673012) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369885) (lf 7231889365801174908940) (lf 8389369885) (lf 8389369885)) (node (lf 17249018049) (lf 9445831948510564352062) (lf 17249018049) (lf 17249018049))) (node (node (lf 1368227) (lf 1116988373152940060) (lf 1368227) (lf 1368227)) (node (lf 69823216705567) (lf 116007603994632) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076870068535266164902) (lf 7674728318260832927758) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490127))) (node (node (node (lf 1409359877) (lf 116561319460892) (lf 1409359877) (lf 1409359877)) (node (lf 1351139264657915916) (lf 7600896314765679738910) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 119311039013001) (lf 7674476113383164837896) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528305913909) (lf 9445795905419894161444) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301985295) (lf 1144030866671910996) (lf 5301985295) (lf 5301985295)) (node (lf 3557187605) (lf 7084360467899201519662) (lf 3557187605) (lf 3557187605)) (node (lf 1098995421161226388) (lf 9003056017858387312648) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9372081034555501134010) (lf 104465416306744) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 6715326495144419672198) (lf 7822284261949826400280) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911276715) (lf 7822284278442500816950) (lf 105015911276715) (lf 105015911276715)) (node (lf 1990885) (lf 855760899175546892) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 9445831973799331790956) (lf 3178773) (lf 3178773))) (node (node (lf 30239724216359) (lf 1116992771199516700) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200686117023) (lf 1098994316951322636) (lf 140200686117023) (lf 140200686117023)) (node (lf 1049465172316979368) (lf 7674593213570546450452) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3309929))) (node (node (node (lf 13221666949) (lf 1144021518340046878) (lf 13221666949) (lf 13221666949)) (node (lf 97318524510351) (lf 9150512888952648220702) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906463885) (lf 6125057697579801018376) (lf 15906463885) (lf 15906463885)) (node (lf 9298276040563618513108) (lf 8781505954281794551846) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 122893) (lf 6198817661073102192664) (lf 122893) (lf 122893)) (node (lf 134152566751380) (lf 9297996778346138517550) (lf 134152566751380) (lf 134152566751380)) (node (lf 2023575) (lf 8781289767206029213708) (lf 2023575) (lf 2023575)) (node (lf 70927023726655) (lf 1071984266475061352) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 12550660251) (lf 9372062965723380514840) (lf 12550660251) (lf 12550660251)) (node (lf 483381) (lf 7822347331036307374138) (lf 483381) (lf 483381)) (node (lf 7047258181) (lf 8781532961585907662860) (lf 7047258181) (lf 7047258181)) (lf 3195179)) (node (node (lf 8486285992611741450374) (lf 927851479636181020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 532543) (lf 1071972720797663268) (lf 532543) (lf 532543)) (node (lf 9224444023324234301610) (lf 7674728321559367811092) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424633))) (node (node (node (lf 2751668233) (lf 927848737836482614) (lf 2751668233) (lf 2751668233)) (node (lf 8781505959783715651750) (lf 6862999535715749363752) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858267791) (lf 7010528434717234380808) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114783975) (lf 1044931881982558250) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004497941) (lf 7822176175558769311768) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220161190) (lf 9298113871936450363438) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885001) (lf 8781388846397831544844) (lf 16711885001) (lf 16711885001)) (node (lf 70927023841401) (lf 1153029265336860728) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 104464276177038) (lf 819747494782369820) (lf 104464276177038) (lf 104464276177038)) (node (lf 1564735) (lf 9371900858127027437632) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 8707601871202370748430) (lf 16443547813) (lf 16443547813)) (lf 3195197)) (node (node (lf 128104447402149) (lf 6641584558137745408030) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953940565910645915652) (lf 1098994318964588586) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140203773452495) (lf 765702100364902436) (lf 140203773452495) (lf 140203773452495)) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 98966985670684) (lf 1597573) (lf 1597573)) (node (lf 1053944579064422562) (lf 7084360459103108497438) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 57729796874309) (lf 1099008065611399276) (lf 57729796874309) (lf 57729796874309)) (node (lf 1657395038865129552) (lf 1153011673150717988) (lf 1657395038865129552) (lf 1657395038865129552))) (node (node (lf 13624254603) (lf 1135014321366990912) (lf 13624254603) (lf 13624254603)) (node (lf 133603213615283) (lf 7600959370658021179432) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728707) (lf 8560145008904202862600) (lf 1728707) (lf 1728707)) (node (lf 8523849851) (lf 9445615764733333897258) (lf 8523849851) (lf 8523849851))) (node (node (lf 1237015) (lf 7379517368183718068248) (lf 1237015) (lf 1237015)) (node (lf 66524279021593) (lf 9298059832039456702516) (lf 66524279021593) (lf 66524279021593)) (node (lf 17181638864) (lf 8781415867995595816972) (lf 17181638864) (lf 17181638864)) (node (lf 3195139) (lf 9003074065242245660740) (lf 3195139) (lf 3195139))) (node (node (lf 3557105701) (lf 837768490630152220) (lf 3557105701) (lf 3557105701)) (node (lf 69823216607263) (lf 1044951121154342920) (lf 69823216607263) (lf 69823216607263)) (node (lf 8121032745) (lf 9002947934765865107470) (lf 8121032745) (lf 8121032745)) (lf 3490133))) (node (node (node (lf 2483134469) (lf 138551552344092) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810471) (lf 9371783745845017919518) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560226109437932765320) (lf 9002641686692668473352) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 112434676543674628493180980) (lf 7674611237864660615206) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 113811198697611) (lf 756688302966538264) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825639445) (lf 9371756733043346669614) (lf 3825639445) (lf 3825639445)) (node (lf 974919) (lf 9445795890026731372552) (lf 974919) (lf 974919)) (node (lf 8389566573) (lf 140749300564024) (lf 8389566573) (lf 8389566573))) (node (node (lf 31337759285257) (lf 7600959361861928157208) (lf 31337759285257) (lf 31337759285257)) (node (lf 102816351084699) (lf 9150539923744552026166) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 1062926485121597452) (lf 1990887) (lf 1990887)) (lf 3375385)) (node (node (lf 88859811120682653817520134) (lf 900822184887795740) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015911243935) (lf 950363984509779982) (lf 105015911243935) (lf 105015911243935)) (node (lf 7449976939) (lf 765693304271880212) (lf 7449976939) (lf 7449976939)) (lf 3408241))) (node (node (node (lf 2617368583) (lf 878307492130979886) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221927) (lf 9298113863140357341214) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906414733) (lf 7674584199774221926408) (lf 15906414733) (lf 15906414733)) (node (lf 9298262528114529304756) (lf 8707800042780114944038) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 106505) (lf 7379409281792660979736) (lf 106505) (lf 106505)) (node (lf 1499191) (lf 7822284274044454305838) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 8559955859918876213260) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711701987074490430) (lf 1153051258791133292) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1946329101) (lf 810734797835190300) (lf 1946329101) (lf 1946329101)) (node (lf 1024059) (lf 9298276008120105762874) (lf 1024059) (lf 1024059)) (node (lf 7315693605) (lf 8707800028486463782924) (lf 7315693605) (lf 7315693605)) (lf 3457327)) (node (node (lf 31338833174565) (lf 1144024264971190300) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953567408) (lf 116009617260582) (lf 12953567408) (lf 12953567408)) (node (lf 16980484325) (lf 9445795896623801139220) (lf 16980484325) (lf 16980484325)) (lf 3539321))) (node (node (node (lf 92919001325703) (lf 864793393975787578) (lf 92919001325703) (lf 92919001325703)) (node (lf 106114751783081) (lf 7822230227550390878248) (lf 106114751783081) (lf 106114751783081)) (node (lf 1071971074416656582) (lf 8707628889501600137224) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2039929) (lf 801734195918815274) (lf 2039929) (lf 2039929))) (node (node (lf 83417800140907063963435012) (lf 6715398552731947221016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 7084369478396991160372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 7010510422517748121612) (lf 680011) (lf 680011)) (node (lf 8658083905) (lf 1153049056546455608) (lf 8658083905) (lf 8658083905))) (node (node (lf 253977) (lf 927833887449874460) (lf 253977) (lf 253977)) (node (lf 69823350956091) (lf 9298086864632337252424) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449944167) (lf 792727002435371022) (lf 7449944167) (lf 7449944167)) (lf 3547567)) (node (node (lf 97318121808009) (lf 7379454321087469649950) (lf 97318121808009) (lf 97318121808009)) (node (lf 15369674949) (lf 116011631509572) (lf 15369674949) (lf 15369674949)) (node (lf 1144045712696983758) (lf 8707628904894762926116) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 878297595049787416)))) (node (node (node (node (lf 1597575) (lf 107214866432028) (lf 1597575) (lf 1597575)) (node (lf 352293) (lf 9297969747952281223198) (lf 352293) (lf 352293)) (node (lf 99135754527527676485877768) (lf 5460866824533992112136) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846332147) (lf 8560226089090658467876) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 954873085252239432) (lf 13624500363) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 9150512894450206359592) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135043605) (lf 8781532959386884407304) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599027) (lf 9003056036550084984874) (lf 16980599027) (lf 16980599027))) (node (node (lf 10671562903) (lf 7084387477402337886232) (lf 10671562903) (lf 10671562903)) (node (lf 94300641405253634983526424) (lf 9298276004821570879540) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 843877) (lf 855780695619387404) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 9445777915210640457808) (lf 3318163) (lf 3318163))) (node (node (lf 125905424130181) (lf 954862082686615580) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115691405487) (lf 950349690724188172) (lf 106115691405487) (lf 106115691405487)) (node (lf 136904835915977) (lf 9445777878926756741134) (lf 136904835915977) (lf 136904835915977)) (lf 3473751))) (node (node (node (lf 9463472261) (lf 878304192522305566) (lf 9463472261) (lf 9463472261)) (node (lf 34637770711055) (lf 9150449838557864919070) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663051) (lf 7010402333927667777544) (lf 1663051) (lf 1663051)) (node (lf 139104664576181) (lf 9445498668943998795814) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 113811198828687) (lf 837753097467166744) (lf 113811198828687) (lf 113811198828687)) (node (lf 7852171301) (lf 7600878309163263246382) (lf 7852171301) (lf 7852171301)) (node (lf 1777863) (lf 6124958620587021942796) (lf 1777863) (lf 1777863)) (node (lf 139105067245805) (lf 1062957276011003972) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84122707067016) (lf 9371846792941266337816) (lf 84122707067016) (lf 84122707067016)) (node (lf 1126004372998078618) (lf 7379562422871689527354) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925315) (lf 7231979437793722482700) (lf 1925315) (lf 1925315)) (lf 3260709)) (node (node (lf 127005338443943) (lf 1135009369000722460) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200551833775) (lf 116008409301012) (lf 140200551833775) (lf 140200551833775)) (node (lf 16846266603) (lf 1044931880506163220) (lf 16846266603) (lf 16846266603)) (lf 3506545))) (node (node (node (lf 13355786375) (lf 837768497676632116) (lf 13355786375) (lf 13355786375)) (node (lf 105015105904807) (lf 9372080983420424912926) (lf 105015105904807) (lf 105015105904807)) (node (lf 129755929673868) (lf 792724803009429512) (lf 129755929673868) (lf 129755929673868)) (node (lf 8121147447) (lf 8781713119864653971494) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 9371657641756916432920) (lf 3422724115) (lf 3422724115)) (node (lf 34638307680295) (lf 7600959373956556062766) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901657) (lf 6272631652368769122316) (lf 8120901657) (lf 8120901657)) (node (lf 141304358887615) (lf 1098976173398360114) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1302559) (lf 900806791724777500) (lf 1302559) (lf 1302559)) (node (lf 8389140533) (lf 9298059838636526469184) (lf 8389140533) (lf 8389140533)) (node (lf 15906709733) (lf 9445777877827245113356) (lf 15906709733) (lf 15906709733)) (lf 3227955)) (node (node (lf 57728185999399) (lf 1144027563506122780) (lf 57728185999399) (lf 57728185999399)) (node (lf 17181450416) (lf 950357389318963242) (lf 17181450416) (lf 17181450416)) (node (lf 7449960495) (lf 792724804888477732) (lf 7449960495) (lf 7449960495)) (lf 3391869))) (node (node (node (lf 110512261111941) (lf 1116999922454822970) (lf 110512261111941) (lf 110512261111941)) (node (lf 105564995961000) (lf 7084369471799921393704) (lf 105564995961000) (lf 105564995961000)) (node (lf 1071970524325265550) (lf 96766150508552) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 70926621024313) (lf 936842186350592042) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 99516071190675) (lf 7600842268271616311320) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524279136309) (lf 9371765743541136310324) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056403) (lf 8707610877302113878028) (lf 2056403) (lf 2056403)) (node (lf 8658034753) (lf 8707746012778725933118) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362313753) (lf 1144006672784883740) (lf 4362313753) (lf 4362313753)) (node (lf 35738356146207) (lf 9372081006510169096264) (lf 35738356146207) (lf 35738356146207)) (node (lf 16577798375) (lf 8781415869095107444750) (lf 16577798375) (lf 16577798375)) (lf 3342661)) (node (node (lf 792726454291169416) (lf 9297915704756752678942) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5302198343) (lf 134154580000884) (lf 5302198343) (lf 5302198343)) (node (lf 1144045712428351662) (lf 882802294994272292) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 864780748853870616))))) (node (node (node (node (node (lf 90119) (lf 1116999920173121560) (lf 90119) (lf 90119)) (node (lf 1044931881915941000) (lf 7084333437505344225310) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13893165191) (lf 130856044576824) (lf 13893165191) (lf 13893165191)) (node (lf 7449944145) (lf 1153018272636993572) (lf 7449944145) (lf 7449944145))) (node (node (lf 900812294652502150) (lf 927847081589628992) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 92484965266054652776169490) (lf 9150422822457658785832) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 663625) (lf 1071953477465128968) (lf 663625) (lf 663625)) (node (lf 141303956283625) (lf 1153014971685601322) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 117110136283269) (lf 6862999526919656341528) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279136281) (lf 7600923348458071916596) (lf 66524279136281) (lf 66524279136281)) (node (lf 137453047988378) (lf 6567806579146423091212) (lf 137453047988378) (lf 137453047988378)) (node (lf 17249050873) (lf 8707908142365311565886) (lf 17249050873) (lf 17249050873))) (node (node (lf 352291) (lf 900815587817930780) (lf 352291) (lf 352291)) (node (lf 69823216705591) (lf 950340894362599432) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040911015) (lf 1153018271160598542) (lf 16040911015) (lf 16040911015)) (lf 3408207))) (node (node (node (lf 1597587) (lf 113260637044764) (lf 1597587) (lf 1597587)) (node (lf 303117) (lf 9297978755151535980574) (lf 303117) (lf 303117)) (node (lf 114912455598217) (lf 630578718380752904) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007157) (lf 9445777891021384646692) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 1135020368882270286) (lf 1171471) (lf 1171471)) (node (lf 31339638579221) (lf 9372062974519473537064) (lf 31339638579221) (lf 31339638579221)) (node (lf 972894631594852500) (lf 9445669789237164769288) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114816699) (lf 9445831937515448074282) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671546503) (lf 9371783742546483036184) (lf 10671546503) (lf 10671546503)) (node (lf 4228341803) (lf 9371783759039157452854) (lf 4228341803) (lf 4228341803)) (node (lf 106994141370981130044981282) (lf 1071953477733564428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 9445804950002544263272) (lf 3326217) (lf 3326217))) (node (node (lf 8412526037914533249156) (lf 864791188308672540) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200686117047) (lf 950367282910494732) (lf 140200686117047) (lf 140200686117047)) (node (lf 136904835670185) (lf 6567779561946705330196) (lf 136904835670185) (lf 136904835670185)) (lf 3178857))) (node (node (node (lf 11074117765) (lf 954870333990141982) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594819598) (lf 9298059819944828796958) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027415693) (lf 6272559592575707807752) (lf 14027415693) (lf 14027415693)) (node (lf 139104664461493) (lf 936839987327336486) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 927837191354310790) (lf 1116976278524887064) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 134702322458773) (lf 7379535394676855488558) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728663) (lf 7231763265011608305676) (lf 1728663) (lf 1728663)) (node (lf 139105000128748) (lf 1098992670099800144) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 118757524668552) (lf 9298113859841822457880) (lf 118757524668552) (lf 118757524668552)) (node (lf 532539) (lf 9371810782835944980538) (lf 532539) (lf 532539)) (node (lf 8929278100447367282850) (lf 9002866868873060663308) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260711)) (node (node (lf 127005875298439) (lf 1116998268757737500) (lf 127005875298439) (lf 127005875298439)) (node (lf 9371810785588483047582) (lf 950363985986175012) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040943787) (lf 1062930883168108564) (lf 16040943787) (lf 16040943787)) (lf 3252619))) (node (node (node (lf 13356032135) (lf 878304194132918326) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 7379481348182792060968) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465358) (lf 792727002032717832) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130743) (lf 855780697632653354) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 7084306412609045069848) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 9150512897748741242926) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777865) (lf 7674584201973245181964) (lf 1777865) (lf 1777865)) (node (lf 1153061708850118846) (lf 1071961172301299768) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 87421510402190) (lf 1144001175226662940) (lf 87421510402190) (lf 87421510402190)) (node (lf 8389042205) (lf 9371873836529263165504) (lf 8389042205) (lf 8389042205)) (node (lf 15906676933) (lf 792714907807285262) (lf 15906676933) (lf 15906676933)) (lf 3277113)) (node (node (lf 57728185999369) (lf 1144050653250650140) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 1044951123436044330) (lf 1613893) (lf 1613893)) (node (lf 140203773485263) (lf 8781397866791225835556) (lf 140203773485263) (lf 140203773485263)) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 107212987154460) (lf 1138821) (lf 1138821)) (node (lf 102816082649227) (lf 9150368773764572102686) (lf 102816082649227) (lf 102816082649227)) (node (lf 57729259987013) (lf 1062965523690389572) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657385143260479568) (lf 1044925280483213348) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 9597722763) (lf 1116998271643877440) (lf 9597722763) (lf 9597722763)) (node (lf 100617462112403) (lf 9150449844055423057960) (lf 100617462112403) (lf 100617462112403)) (node (lf 1712329) (lf 1044909887320424456) (lf 1712329) (lf 1712329)) (node (lf 1153058410315186392) (lf 8707718980185845383210) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 7822230218758660702340) (lf 9297969744653746339864) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 66524279119897) (lf 9371810779537410097204) (lf 66524279119897) (lf 66524279119897)) (node (lf 778319) (lf 7674611223571009454092) (lf 778319) (lf 778319)) (node (lf 1157564759124410560) (lf 8707800059272789360708) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1400995) (lf 1135002771930857500) (lf 1400995) (lf 1400995)) (node (lf 34638307647519) (lf 950363984107126792) (lf 34638307647519) (lf 34638307647519)) (node (lf 1908841) (lf 8560226076996030562318) (lf 1908841) (lf 1908841)) (lf 3539279))) (node (node (node (lf 2483101701) (lf 136350381572124) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 7822257243650597011486) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 8559919828922833928200) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727329169461) (lf 9445831934216913190948) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43433863667727) (lf 1135043458626453624) (lf 43433863667727) (lf 43433863667727)) (node (lf 7852171315) (lf 7379508373079091216430) (lf 7852171315) (lf 7852171315)) (node (lf 778329) (lf 9445777875628221857800) (lf 778329) (lf 778329)) (node (lf 2072701) (lf 127555160834104) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 9150449835259330035736) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 9150449851752004452406) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876163) (lf 882782497342423052) (lf 1876163) (lf 1876163)) (node (lf 3195157) (lf 9445831974898843418734) (lf 3195157) (lf 3195157))) (node (node (lf 88858040197222780681601030) (lf 1135007169977434140) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911309487) (lf 1153037512479866892) (lf 105015911309487) (lf 105015911309487)) (node (lf 1117020816129196200) (lf 8560036929110215540756) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3342697))) (node (node (node (lf 13221798021) (lf 864783498371137576) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221931) (lf 9298086841542593069086) (lf 131403519221931) (lf 131403519221931)) (node (lf 15906513093) (lf 6272631650169745866760) (lf 15906513093) (lf 15906513093)) (node (lf 9298276040563618513076) (lf 7674728331454972461094) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 122889) (lf 6420178589958019465240) (lf 122889) (lf 122889)) (node (lf 1098977826827436180) (lf 9371783754641110941742) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108004269683425430) (lf 9445372553860781031436) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 115457138711704186634747998) (lf 1153049059767877736) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12550627475) (lf 9372080980121890029592) (lf 12550627475) (lf 12550627475)) (node (lf 3959857181) (lf 9150539925943575281722) (lf 3959857181) (lf 3959857181)) (node (lf 7047258149) (lf 9002893890470824935436) (lf 7047258149) (lf 7047258149)) (lf 3244331)) (node (node (lf 8486322021408760414342) (lf 954873077803057180) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592313) (lf 1153037514090479652) (lf 4362592313) (lf 4362592313)) (node (lf 1941613) (lf 8560226080294565445652) (lf 1941613) (lf 1941613)) (lf 3449251))) (node (node (node (lf 4899151881) (lf 954870335600754742) (lf 4899151881) (lf 4899151881)) (node (lf 8781442908838841073806) (lf 7084360464600666636328) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967695) (lf 7231889363602151653384) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114783927) (lf 1062946280492073002) (lf 17114783927) (lf 17114783927))) (node (node (lf 46731190542357) (lf 9150341748868272947224) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161174) (lf 9298276001523035996206) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564270233) (lf 9445471633052583362572) (lf 14564270233) (lf 14564270233)) (node (lf 8658083965) (lf 1044949469739221048) (lf 8658083965) (lf 8658083965))) (node (node (lf 855771350710796430) (lf 837761893560287260) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738356244535) (lf 9298276011418640646208) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369543845) (lf 8781388847497343172622) (lf 15369543845) (lf 15369543845)) (lf 3244351)) (node (node (lf 97318121824393) (lf 6715371534432717832222) (lf 97318121824393) (lf 97318121824393)) (node (lf 14295834821) (lf 1153037514493132842) (lf 14295834821) (lf 14295834821)) (node (lf 140203773452463) (lf 7010528450110397169700) (lf 140203773452463) (lf 140203773452463)) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 100066497314844) (lf 1138823) (lf 1138823)) (node (lf 1053937981793255562) (lf 7379508364282998194206) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535120437257) (lf 1153051261139943532) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990771) (lf 7674701308757696561188) (lf 1990771) (lf 1990771))) (node (node (lf 10403045515) (lf 1144019869408149568) (lf 10403045515) (lf 10403045515)) (node (lf 6863008549520194945170) (lf 9150485872852442087464) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1990867) (lf 8707718961494147710984) (lf 1990867) (lf 1990867)) (node (lf 8389615675) (lf 8560226092389193351210) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 7600878297068635340824) (lf 3691192343) (lf 3691192343)) (node (lf 94298575369917379513745432) (lf 9371846808334429126708) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1769680) (lf 9445498654650347634700) (lf 1769680) (lf 1769680)) (node (lf 3219847) (lf 9445795923012080205892) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414891845003001860) (lf 864790088797028380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 96111964126363120197550110) (lf 1062965519663857672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7047028777) (lf 8707908115977032499214) (lf 7047028777) (lf 7047028777)) (lf 3539285))) (node (node (node (lf 2483200005) (lf 139648916504604) (lf 2483200005) (lf 2483200005)) (node (lf 34637770743823) (lf 7379562407478526738462) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262138234951729288) (lf 9445363544462503018504) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 112434676557187076642734132) (lf 8560054953404329705510) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 96217938911367) (lf 783709901133414424) (lf 96217938911367) (lf 96217938911367)) (node (lf 7852204085) (lf 6863008546213539004462) (lf 7852204085) (lf 7852204085)) (node (lf 581655) (lf 9445804897225986129928) (lf 581655) (lf 581655)) (node (lf 114852675792889672658419804) (lf 936853187909517374) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3825410057) (lf 7822320290746845429784) (lf 3825410057) (lf 3825410057)) (node (lf 138001260109995) (lf 9371900852629469298742) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 1071933684510556172) (lf 1892547) (lf 1892547)) (lf 3522841)) (node (node (lf 88859811120685952352403462) (lf 927843783054671900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200551866543) (lf 1071972719321268238) (lf 140200551866543) (lf 140200551866543)) (node (lf 7315742763) (lf 7231889370199221420052) (lf 7315742763) (lf 7315742763)) (lf 3441009))) (node (node (node (lf 9597689991) (lf 900815593925050414) (lf 9597689991) (lf 9597689991)) (node (lf 105015240155279) (lf 9371900839435329765406) (lf 105015240155279) (lf 105015240155279)) (node (lf 129756332376260) (lf 8560027915313891016712) (lf 129756332376260) (lf 129756332376260)) (node (lf 9298276040562678857908) (lf 9002947947960004640806) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 663565) (lf 7600770210677578252312) (lf 663565) (lf 663565)) (node (lf 34638441930803) (lf 9150449847353957941294) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973385241) (lf 9002677717688710758412) (lf 5973385241) (lf 5973385241)) (node (lf 141304358985967) (lf 1099009162774216814) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 237589) (lf 819741997224149020) (lf 237589) (lf 237589)) (node (lf 8389091357) (lf 7600959383852160712768) (lf 8389091357) (lf 8389091357)) (node (lf 7852564549) (lf 8707908114877520871436) (lf 7852564549) (lf 7852564549)) (lf 3522863)) (node (node (lf 22542605918217) (lf 954876376337989660) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441922736) (lf 1044951123167608870) (lf 140750441922736) (lf 140750441922736)) (node (lf 138554371817700) (lf 9445804903823055896596) (lf 138554371817700) (lf 138554371817700)) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 878307492936286266) (lf 110511187370119) (lf 110511187370119)) (node (lf 105564995961000) (lf 9150395800859894513704) (lf 105564995961000) (lf 105564995961000)) (node (lf 936862535504150670) (lf 8781415865796572561416) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 70926621122665) (lf 9002812842170206535722) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 83418980840614172431630340) (lf 6862972505321892069400) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953558581) (lf 7379517383576880857140) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007699) (lf 7231871351402665394188) (lf 1007699) (lf 1007699)) (node (lf 8658067577) (lf 1153051255569743928) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362330137) (lf 954855485616750620) (lf 4362330137) (lf 4362330137)) (node (lf 35738356211759) (lf 9150539933640156676168) (lf 35738356211759) (lf 35738356211759)) (node (lf 7047274535) (lf 765690005736996878) (lf 7047274535) (lf 7047274535)) (lf 3178821)) (node (node (lf 128104984289445) (lf 7600815249972386922526) (lf 128104984289445) (lf 128104984289445)) (node (lf 14295801989) (lf 116012436815952) (lf 14295801989) (lf 14295801989)) (node (lf 1144045712696983726) (lf 8781415881189735350308) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 810737553325326360)))) (node (node (node (node (lf 1204363) (lf 105564055535644) (lf 1204363) (lf 1204363)) (node (lf 2885984269) (lf 6863008537417445982238) (lf 2885984269) (lf 2885984269)) (node (lf 99135754527527676485861384) (lf 6051162634893771505672) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443662515) (lf 8707800041680603316260) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 1135017070347386952) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 9298086847040151207976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632900) (lf 8560226073697495678984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980599019) (lf 9445777894319919530026) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893319) (lf 7379535382582227583000) (lf 10268893319) (lf 10268893319)) (node (lf 94300641436780481776779288) (lf 9372062981116543303732) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 876647) (lf 882802293383659532) (lf 876647) (lf 876647)) (node (lf 3514795) (lf 8781713142954398154832) (lf 3514795) (lf 3514795))) (node (node (lf 125906229436549) (lf 1116991671687872540) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691405471) (lf 950352989259120652) (lf 106115691405471) (lf 106115691405471)) (node (lf 136904835915945) (lf 8781713106670514438158) (lf 136904835915945) (lf 136904835915945)) (lf 3490135))) (node (node (node (lf 10000343173) (lf 864780749256523806) (lf 10000343173) (lf 10000343173)) (node (lf 61027123585063) (lf 9298023791147809767454) (lf 61027123585063) (lf 61027123585063)) (node (lf 1695947) (lf 7674485120582419595272) (lf 1695947) (lf 1695947)) (node (lf 134706483601589) (lf 96768163774502) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 783713206178758790) (lf 864774695634042904) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7852171285) (lf 9150404811357684154414) (lf 7852171285) (lf 7852171285)) (node (lf 2023641) (lf 6272532573176966791180) (lf 2023641) (lf 2023641)) (node (lf 141304224719085) (lf 1153029268558577732) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 972861642219094152) (lf 7822347312344609701912) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126004372998013082) (lf 7600923351756606799930) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925283) (lf 7674701295563557027852) (lf 1925283) (lf 1925283)) (lf 3309861)) (node (node (lf 100616656707719) (lf 1144016568389681180) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200551833759) (lf 950373880517230612) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906726091) (lf 1062946279015677972) (lf 15906726091) (lf 15906726091)) (lf 3178869))) (node (node (node (lf 10134610055) (lf 878304193998700596) (lf 10134610055) (lf 10134610055)) (node (lf 96218744414351) (lf 6641611585233067819048) (lf 96218744414351) (lf 96218744414351)) (node (lf 129756332327052) (lf 747672308692598792) (lf 129756332327052) (lf 129756332327052)) (node (lf 8523800631) (lf 9445795906519405789222) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 6420223625954293252120) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 7822320302841473335342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777877) (lf 792723703766220812) (lf 1777877) (lf 1777877)) (node (lf 140204578824383) (lf 8781505960878864318514) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 4228112399) (lf 927828389891653660) (lf 4228112399) (lf 4228112399)) (node (lf 1024065) (lf 9371846814931498893376) (lf 1024065) (lf 1024065)) (node (lf 16443580645) (lf 8781713105571002810380) (lf 16443580645) (lf 16443580645)) (lf 3424567)) (node (node (lf 57727112241161) (lf 1117009263874179100) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 116009885696042) (lf 565315) (lf 565315)) (node (lf 8523735119) (lf 747687701855387684) (lf 8523735119) (lf 8523735119)) (lf 3416479))) (node (node (node (lf 110512261243017) (lf 1135014320964337722) (lf 110512261243017) (lf 110512261243017)) (node (lf 12886352040) (lf 7822239234749645635624) (lf 12886352040) (lf 12886352040)) (node (lf 1712209) (lf 855780695350951944) (lf 1712209) (lf 1712209)) (node (lf 113643749955258445950943320) (lf 1044928579018096682) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 117108257235091) (lf 7822203197156533583896) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558569) (lf 7084387492795500675124) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728667) (lf 8781397853597086302220) (lf 1728667) (lf 1728667)) (node (lf 17249067261) (lf 8560226103384309628990) (lf 17249067261) (lf 17249067261))) (node (node (lf 532509) (lf 810743593928343580) (lf 532509) (lf 532509)) (node (lf 69823350956079) (lf 9150539936938691559502) (lf 69823350956079) (lf 69823350956079)) (node (lf 15638257863) (lf 882802293517877262) (lf 15638257863) (lf 15638257863)) (lf 3375433)) (node (node (lf 1044931881915957412) (lf 9371702681051725103134) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13893181639) (lf 1062965522482430002) (lf 13893181639) (lf 13893181639)) (node (lf 7449976937) (lf 936845490522816548) (lf 7449976937) (lf 7449976937)) (lf 878307490654584856))))) (node (node (node (node (node (lf 155655) (lf 1135014318682636312) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 7379481342685233922078) (lf 1400875) (lf 1400875)) (node (lf 15503777927) (lf 134154579509304) (lf 15503777927) (lf 15503777927)) (node (lf 8657936489) (lf 801730897383931940) (lf 8657936489) (lf 8657936489))) (node (node (lf 900812294652502148) (lf 927848738507571264) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 92487031319406406334308386) (lf 9371783751342576058408) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14027448521) (lf 1153018270757945352) (lf 14027448521) (lf 14027448521)) (node (lf 1153058410315284712) (lf 7231979454286396899370) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 810731505810817156) (lf 7084360455804573614104) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953542169) (lf 7822284277342989189172) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369941) (lf 765688906225369100) (lf 8389369941) (lf 8389369941)) (node (lf 141304224751809) (lf 9003056047545201262654) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 417827) (lf 927837185984806940) (lf 417827) (lf 417827)) (node (lf 34638576082975) (lf 950350789967396872) (lf 34638576082975) (lf 34638576082975)) (node (lf 16577781927) (lf 1062927584633225230) (lf 16577781927) (lf 16577781927)) (lf 3440975))) (node (node (node (lf 7158066364012550996100) (lf 113262784528412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 892965) (lf 9371765731446508404766) (lf 892965) (lf 892965)) (node (lf 128106595131529) (lf 7010393326728413020168) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727597867093) (lf 8781713118765142343716) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154370575) (lf 1144027568137027662) (lf 3154370575) (lf 3154370575)) (node (lf 64325255864371) (lf 9372080988917983051816) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098997070630109332) (lf 8707908112678497615880) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16846315707) (lf 936846590839750706) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282224791) (lf 7379562404179991855128) (lf 12282224791) (lf 12282224791)) (node (lf 3959840811) (lf 7379562420672666271798) (lf 3959840811) (lf 3959840811)) (node (lf 1892581) (lf 1098975075497836556) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 9445831971600308535400) (lf 3375377) (lf 3375377))) (node (node (lf 1026919682161262724) (lf 900819985864507420) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115691307167) (lf 1044951121422778380) (lf 106115691307167) (lf 106115691307167)) (node (lf 1117020816129425608) (lf 738671706507608084) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211625))) (node (node (node (lf 13221601413) (lf 1116999920575774750) (lf 13221601413) (lf 13221601413)) (node (lf 97318524510375) (lf 9371846796239801221150) (lf 97318524510375) (lf 97318524510375)) (node (lf 15906463941) (lf 7674512142180183867400) (lf 15906463941) (lf 15906463941)) (node (lf 139104664330421) (lf 1044926379994841126) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7600842271574514024582) (lf 1134990677302804504) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 99517749035156) (lf 7822257252446690033710) (lf 99517749035156) (lf 99517749035156)) (node (lf 2023623) (lf 8559928838321111941132) (lf 2023623) (lf 2023623)) (node (lf 140754468897004) (lf 1153035865628344400) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 10671579283) (lf 9371900836136794882072) (lf 10671579283) (lf 10671579283)) (node (lf 4362559517) (lf 7822320309438543102010) (lf 4362559517) (lf 4362559517)) (node (lf 1876069) (lf 7674728317161321299980) (lf 1876069) (lf 1876069)) (lf 3326247)) (node (node (lf 6715398561535624495238) (lf 1135012667535654940) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1581121) (lf 1044951123033391140) (lf 1581121) (lf 1581121)) (node (lf 16846250155) (lf 1098959680723943444) (lf 16846250155) (lf 16846250155)) (lf 3375481))) (node (node (node (lf 7305658333200028598407) (lf 864791194952532022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 9371729708147047514152) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 6567806576947399835656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114783987) (lf 882802295396925482) (lf 17114783987) (lf 17114783987))) (node (node (lf 7748434236364146507923) (lf 7379454317788934766616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 9298086850338686091310) (lf 135801968418983) (lf 135801968418983)) (node (lf 2040025) (lf 8560027917512914272268) (lf 2040025) (lf 2040025)) (node (lf 1148555360443678910) (lf 936856480001851448) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 104464276209814) (lf 783718697226534940) (lf 104464276209814) (lf 104464276209814)) (node (lf 1024029) (lf 9150539929242110165056) (lf 1024029) (lf 1024029)) (node (lf 15906676901) (lf 6272631653468280750094) (lf 15906676901) (lf 15906676901)) (lf 3309881)) (node (node (lf 97318121824421) (lf 1144052852273938460) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953940559313576148996) (lf 1062965521945559082) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140203773485231) (lf 792727003911766052) (lf 140203773485231) (lf 140203773485231)) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 92369915805724) (lf 1204357) (lf 1204357)) (node (lf 129205167055019) (lf 9297942726354516951070) (lf 129205167055019) (lf 129205167055019)) (node (lf 40136939708425) (lf 1062977069569114216) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395038999380048) (lf 1062939679261130788) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 10403029131) (lf 1116999922857476160) (lf 10403029131) (lf 10403029131)) (node (lf 133602945179827) (lf 9298023796645367906344) (lf 133602945179827) (lf 133602945179827)) (node (lf 696403) (lf 1062924286098341896) (lf 696403) (lf 696403)) (node (lf 1153058410180968664) (lf 7674728333653995716650) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 954862087049461892) (lf 9371756720948718764056) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023593) (lf 7600959377255090946100) (lf 66524816023593) (lf 66524816023593)) (node (lf 1040479) (lf 8560054939110678544396) (lf 1040479) (lf 1040479)) (node (lf 3162371) (lf 9003056050843736145988) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 1144009971319816220) (lf 1466531) (lf 1466531)) (node (lf 69823216672815) (lf 950367282642059272) (lf 69823216672815) (lf 69823216672815)) (node (lf 7047274569) (lf 8707800029585975410702) (lf 7047274569) (lf 7047274569)) (lf 3375445))) (node (node (node (lf 4630585349) (lf 136352529055772) (lf 4630585349) (lf 4630585349)) (node (lf 34637770743847) (lf 9150422816960100646942) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262142083443769540) (lf 8707493781512778776584) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 112434676557187077582389300) (lf 6567806593440074252326) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 96217938911371) (lf 1144052856904466556) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412501) (lf 9150395804158429397038) (lf 64324987412501) (lf 64324987412501)) (node (lf 974937) (lf 8781713103371979554824) (lf 974937) (lf 974937)) (node (lf 8658067573) (lf 129754184122424) (lf 8658067573) (lf 8658067573))) (node (node (lf 1677893641) (lf 9298023787849274884120) (lf 1677893641) (lf 1677893641)) (node (lf 105015911211163) (lf 9298023804341949300790) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876131) (lf 936825693676175372) (lf 1876131) (lf 1876131)) (lf 3277077)) (node (node (lf 88859811120685952419553314) (lf 1144014369366392860) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105015911309471) (lf 950352989393338382) (lf 105015911309471) (lf 105015911309471)) (node (lf 1117020815994978472) (lf 792727002838024212) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3285391))) (node (node (node (lf 1105927) (lf 810743601377476654) (lf 1105927) (lf 1105927)) (node (lf 105015240155303) (lf 9371873817837565493278) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027366541) (lf 792723703497785352) (lf 14027366541) (lf 14027366541)) (node (lf 9298276040563618382004) (lf 8560172046994641551398) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 5435940873) (lf 6641539518842936737816) (lf 5435940873) (lf 5435940873)) (node (lf 1098977826827436180) (lf 7379562416274619760686) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 792714907673067532) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186634616894) (lf 1071986465498316908) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12550627467) (lf 756691601501437980) (lf 12550627467) (lf 12550627467)) (node (lf 8389091381) (lf 9298113878533520130106) (lf 8389091381) (lf 8389091381)) (node (lf 7852630117) (lf 9445615748240659480588) (lf 7852630117) (lf 7852630117)) (lf 3260715)) (node (node (lf 8486322024707295297670) (lf 1117002666804314140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 532537) (lf 950352991003951142) (lf 532537) (lf 532537)) (node (lf 1024109) (lf 9445777882225291624468) (lf 1024109) (lf 1024109)) (lf 3473785))) (node (node (node (lf 4899282953) (lf 1135014320695902262) (lf 4899282953) (lf 4899282953)) (node (lf 8781505959783715618958) (lf 7379508369780556333096) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813078204559) (lf 7674611221371986198536) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781943) (lf 1098975077511102506) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801155093) (lf 9297915701458217795608) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986125593821334) (lf 9372062977818008420398) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711884953) (lf 6272640659568023879692) (lf 16711884953) (lf 16711884953)) (node (lf 8658083961) (lf 1062963868517138488) (lf 8658083961) (lf 8658083961))) (node (node (lf 2080612377) (lf 864783491727163420) (lf 2080612377) (lf 2080612377)) (node (lf 35738356244527) (lf 9372062987713613070400) (lf 35738356244527) (lf 35738356244527)) (node (lf 9003074085041038983332) (lf 6272640660667535507470) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277119)) (node (node (lf 128104984289447) (lf 6862945487022662680606) (lf 128104984289447) (lf 128104984289447)) (node (lf 15369576645) (lf 116010423550002) (lf 15369576645) (lf 15369576645)) (node (lf 131407143362735) (lf 7674611236765148987428) (lf 131407143362735) (lf 131407143362735)) (lf 107212584484888)))) (node (node (node (node (lf 1204359) (lf 107214597963804) (lf 1204359) (lf 1204359)) (node (lf 1053944578863022218) (lf 7822230222052832739358) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729259970569) (lf 1153052355081388115) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679219) (lf 8707718976887310499876) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 1144021520621748288) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273753084066) (lf 9298059825442386935848) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728659) (lf 8781505937789120135176) (lf 1728659) (lf 1728659)) (node (lf 8523833403) (lf 8707800044979138199594) (lf 8523833403) (lf 8523833403))) (node (node (lf 3691241495) (lf 7822239225953552613400) (lf 3691241495) (lf 3691241495)) (node (lf 94300641436780481776877608) (lf 9298086853637220974644) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 2097368) (lf 801737500090843148) (lf 2097368) (lf 2097368)) (node (lf 3252619) (lf 8707908152260916215888) (lf 3252619) (lf 3252619))) (node (node (lf 99517145063557) (lf 900818886352863260) (lf 99517145063557) (lf 99517145063557)) (node (lf 96114251527134608856891438) (lf 1098994316682887176) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 66527500509225) (lf 8781695092272004923406) (lf 66527500509225) (lf 66527500509225)) (lf 3359063))) (node (node (node (lf 4630683653) (lf 139651063988252) (lf 4630683653) (lf 4630683653)) (node (lf 61027123585067) (lf 7600923336363444011038) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262142083443769480) (lf 6272532570977943535624) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104933028083) (lf 8707628905994274553894) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 113810124955783) (lf 810731499300290584) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325255864341) (lf 7084369475098456277038) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038938879508502) (lf 9445831918823750402056) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141304224768245) (lf 1153025970023694398) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 84628054252196339615170568) (lf 9150485864056349065240) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 855786745484361882) (lf 9298276005921082507318) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892515) (lf 1098955282677432332) (lf 1892515) (lf 1892515)) (lf 3178789)) (node (node (lf 100617059377319) (lf 954865381221548060) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551866527) (lf 950352989795991572) (lf 140200551866527) (lf 140200551866527)) (node (lf 7449960491) (lf 9002776801278559600660) (lf 7449960491) (lf 7449960491)) (lf 3457393))) (node (node (node (lf 10134560903) (lf 900827139535339566) (lf 10134560903) (lf 10134560903)) (node (lf 131404458762415) (lf 9298275992726942973982) (lf 131404458762415) (lf 131404458762415)) (node (lf 114362766885004) (lf 8707601867903835865096) (lf 114362766885004) (lf 114362766885004)) (node (lf 2023543) (lf 8707908129171172032550) (lf 2023543) (lf 2023543))) (node (node (lf 663561) (lf 7822131139562495524888) (lf 663561) (lf 663561)) (node (lf 31339772796967) (lf 9298023799943902789678) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901705) (lf 9445399575458545303564) (lf 8120901705) (lf 8120901705)) (node (lf 141304358985919) (lf 1153055656837644404) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 237581) (lf 837756396002066460) (lf 237581) (lf 237581)) (node (lf 532533) (lf 7822320312737077985344) (lf 532533) (lf 532533)) (node (lf 7852564517) (lf 8781695091172493295628) (lf 7852564517) (lf 7852564517)) (lf 3162419)) (node (node (lf 57727112241189) (lf 1117005965339246620) (lf 57727112241189) (lf 57727112241189)) (node (lf 17181450430) (lf 1071972720931880998) (lf 17181450430) (lf 17181450430)) (node (lf 1957999) (lf 9445831925420820168724) (lf 1957999) (lf 1957999)) (lf 3219847))) (node (node (node (lf 110512261111943) (lf 927848738104918074) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879694504) (lf 9297969753449839362088) (lf 11879694504) (lf 11879694504)) (node (lf 1071971074416656526) (lf 9002776794681489833992) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 70926621122617) (lf 855777391849963562) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 83418980840616371454885892) (lf 7084333434206809341976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772813353) (lf 7600878312461798129716) (lf 31339772813353) (lf 31339772813353)) (node (lf 1007691) (lf 7674593209172499939340) (lf 1007691) (lf 1007691)) (node (lf 70926889590849) (lf 1153055653616320568) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 532511) (lf 1116985074618007580) (lf 532511) (lf 532511)) (node (lf 35738356211743) (lf 9298276015816687157320) (lf 35738356211743) (lf 35738356211743)) (node (lf 7449927719) (lf 8560054940210190172174) (lf 7449927719) (lf 7449927719)) (lf 3195205)) (node (node (lf 128104447385737) (lf 7822176178857304195102) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670170696942895236) (lf 127557510234216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1076488969238724782) (lf 9445498667844487168036) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 878301993096364056)))) (node (node (node (node (lf 1335435) (lf 107215269134364) (lf 1335435) (lf 1335435)) (node (lf 352269) (lf 7084369466302363254814) (lf 352269) (lf 352269)) (node (lf 128107132035271) (lf 6124949611188743929864) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577880243) (lf 8781587017975575740452) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 1144024269602144328) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 9371873823335123632168) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 8707800026287440527368) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980598971) (lf 8781713122063677227050) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282175639) (lf 7822257240352062128152) (lf 12282175639) (lf 12282175639)) (node (lf 94300641436780481642561560) (lf 9372080995515052818484) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 942183) (lf 936845488912203788) (lf 942183) (lf 942183)) (node (lf 3547567) (lf 9003074085033454960744) (lf 3547567) (lf 3547567))) (node (node (lf 810740302977712260) (lf 1135006070465789980) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 140200686117051) (lf 116010289037324) (lf 140200686117051) (lf 140200686117051)) (node (lf 128108608430249) (lf 9003083042754686468110) (lf 128108608430249) (lf 128108608430249)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 878307491057238046) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 9371810767442782191646) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925323) (lf 8559928836122088685576) (lf 1925323) (lf 1925323)) (node (lf 139104933028021) (lf 1044931881714122790) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 927828394254614662) (lf 900803493189877784) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 99517816152213) (lf 9297978763947629002798) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777815) (lf 792711609138135052) (lf 1777815) (lf 1777815)) (node (lf 1153060609606975724) (lf 1044949474571255888) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 118757524684948) (lf 9298086838244058185752) (lf 118757524684948) (lf 118757524684948)) (node (lf 1126002723126591642) (lf 7822284280641524072506) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990851) (lf 8560145011103226118156) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 127005875314855) (lf 900825483422728220) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551768223) (lf 1062965520469164052) (lf 140200551768223) (lf 140200551768223)) (node (lf 15906726059) (lf 801722101290909716) (lf 15906726059) (lf 15906726059)) (lf 3195253))) (node (node (node (lf 11208351879) (lf 864790095440904244) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 6715398561528040243240) (lf 131403384971431) (lf 131403384971431)) (node (lf 1695823) (lf 7674593206973476683784) (lf 1695823) (lf 1695823)) (node (lf 16712130803) (lf 9003083055948826001446) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 6641584554839210524696) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 9150485876150976970798) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368585) (lf 6567779557548658819084) (lf 14564368585) (lf 14564368585)) (node (lf 1153061709118619886) (lf 9003074055346641010738) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 87421577519247) (lf 954849988058529820) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389140509) (lf 7822347334334842257472) (lf 8389140509) (lf 8389140509)) (node (lf 15638241477) (lf 9003074034455920082956) (lf 15638241477) (lf 15638241477)) (lf 3522871)) (node (node (lf 31338833158153) (lf 1135023662652096540) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 950363986388828202) (lf 1614019) (lf 1614019)) (node (lf 8523735087) (lf 7674593222366639472676) (lf 8523735087) (lf 8523735087)) (lf 3506557))) (node (node (node (lf 756688309476966532) (lf 1144021520219095098) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1466419) (lf 9297978760649094119464) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 936845488643768328) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445950812216) (lf 1062942977796014122) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516071190661) (lf 9150368770466037219352) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558553) (lf 9150422829054728552500) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056395) (lf 9002758782482003574796) (lf 2056395) (lf 2056395)) (node (lf 141304359002305) (lf 8707800055974254477374) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 532505) (lf 819750793317302300) (lf 532505) (lf 532505)) (node (lf 69823350956063) (lf 9372081009808703979598) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638257831) (lf 1062946278613024782) (lf 15638257831) (lf 15638257831)) (lf 3424585)) (node (node (lf 8560081976655523119240) (lf 6641611579735509680158) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503794375) (lf 116011630624824) (lf 15503794375) (lf 15503794375)) (node (lf 8657952877) (lf 1044931881579905060) (lf 8657952877) (lf 8657952877)) (lf 900827138058944536))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144021517937393688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 7600842271570151194654) (lf 3959808043) (lf 3959808043)) (node (lf 8486430125394151096454) (lf 1044951124778221630) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726417) (lf 9002812838871671652388) (lf 7315726417) (lf 7315726417))) (node (node (lf 1138699) (lf 954868685058244672) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 7379562412976084877352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1712335) (lf 7674647250169005228040) (lf 1712335) (lf 1712335)) (node (lf 1153058410315284696) (lf 7674701312056231444522) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 954846693886673028) (lf 7379508360984463310872) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524816023605) (lf 9150449850652492824628) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241820701) (lf 7010528436916257636364) (lf 6241820701) (lf 6241820701)) (node (lf 17249050817) (lf 9003083069142965534782) (lf 17249050817) (lf 17249050817))) (node (node (lf 1351843) (lf 954858784151683100) (lf 1351843) (lf 1351843)) (node (lf 69823216705583) (lf 950352988990685192) (lf 69823216705583) (lf 69823216705583)) (node (lf 15503777959) (lf 8781505941087655018510) (lf 15503777959) (lf 15503777959)) (lf 3457359))) (node (node (node (lf 1089541) (lf 116559171977244) (lf 1089541) (lf 1089541)) (node (lf 892941) (lf 7084387480700872769566) (lf 892941) (lf 892941)) (node (lf 128107668971721) (lf 7231754255613330292744) (lf 128107668971721) (lf 128107668971721)) (node (lf 68727597867061) (lf 9003074047650059616292) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301854223) (lf 1135023667417153620) (lf 5301854223) (lf 5301854223)) (node (lf 3557187621) (lf 6862999539014284247086) (lf 3557187621) (lf 3557187621)) (node (lf 9002984002601856041108) (lf 8781695088973470040072) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846250171) (lf 1062947380406353970) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 7600923333064909127704) (lf 12282159239) (lf 12282159239)) (node (lf 34638576115755) (lf 7600923349557583544374) (lf 34638576115755) (lf 34638576115755)) (node (lf 1925349) (lf 1153018271026380812) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 9003083094431732973676) (lf 3522833) (lf 3522833))) (node (node (lf 1368103) (lf 954863182198259740) (lf 1368103) (lf 1368103)) (node (lf 140200686117039) (lf 1062965519932293132) (lf 140200686117039) (lf 140200686117039)) (node (lf 1117020816129425576) (lf 9002749779680795328532) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3260777))) (node (node (node (lf 11074183301) (lf 1135014319085289502) (lf 11074183301) (lf 11074183301)) (node (lf 105015240155307) (lf 7822347315643144585246) (lf 105015240155307) (lf 105015240155307)) (node (lf 13624713357) (lf 8707529810309797806088) (lf 13624713357) (lf 13624713357)) (node (lf 134705544077493) (lf 1062940778772758566) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1006739465) (lf 1143997876691763224) (lf 1006739465) (lf 1006739465)) (node (lf 134152566751396) (lf 9150422825756193669166) (lf 134152566751396) (lf 134152566751396)) (node (lf 1630359) (lf 8707502790911056789516) (lf 1630359) (lf 1630359)) (node (lf 2089087) (lf 1062977067220303976) (lf 2089087) (lf 2089087))) (node (node (lf 10671579275) (lf 9298275989428408090648) (lf 10671579275) (lf 10671579275)) (node (lf 8389140539) (lf 9150485882748046737466) (lf 8389140539) (lf 8389140539)) (node (lf 7852597349) (lf 8707745985290935238668) (lf 7852597349) (lf 7852597349)) (lf 3162411)) (node (node (lf 8486322024707362447522) (lf 1144019866924613660) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362592313) (lf 1062965521542905892) (lf 4362592313) (lf 4362592313)) (node (lf 15772246187) (lf 1153002877057695764) (lf 15772246187) (lf 15772246187)) (lf 3408249))) (node (node (node (lf 1122313) (lf 878307492667850806) (lf 1122313) (lf 1122313)) (node (lf 131404458745999) (lf 6715425583125804515368) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 765686707202113544) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880247) (lf 936845490925469738) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 7600815246673852039192) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 9371873826633658515502) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777817) (lf 8707601870102859120652) (lf 1777817) (lf 1777817)) (node (lf 2105473) (lf 1062957271447273528) (lf 2105473) (lf 2105473))) (node (node (lf 104464276209806) (lf 810740295393411100) (lf 104464276209806) (lf 104464276209806)) (node (lf 11658900736126495391772) (lf 9298113881832055013440) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 16443547845) (lf 7674584203072756809742) (lf 16443547845) (lf 16443547845)) (lf 3178813)) (node (node (lf 92919941079177) (lf 6420223629252828135454) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115941660810297348) (lf 1071972721200316458) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407411798191) (lf 6567806592340562624548) (lf 131407411798191) (lf 131407411798191)) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 107213658325020) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 6862999530218191224862) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 57729259986953) (lf 1153049056546455635) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657395038999347280) (lf 1098968476816965668) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 11476770955) (lf 1135012670153392192) (lf 11476770955) (lf 11476770955)) (node (lf 102816485367955) (lf 9371810772940340330536) (lf 102816485367955) (lf 102816485367955)) (node (lf 1745107) (lf 7674701293364533772296) (lf 1745107) (lf 1745107)) (node (lf 2056315) (lf 9002893906963499352106) (lf 2056315) (lf 2056315))) (node (node (lf 954862087250813060) (lf 7084369463003828371480) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 66524816023577) (lf 9150485879449511854132) (lf 66524816023577) (lf 66524816023577)) (node (lf 17248755921) (lf 8707628891700623392780) (lf 17248755921) (lf 17248755921)) (node (lf 3187075) (lf 8781713136357328388164) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 819754091852234780) (lf 1351717) (lf 1351717)) (node (lf 69823216672799) (lf 950373879711924232) (lf 69823216672799) (lf 69823216672799)) (node (lf 8121032777) (lf 8781587005880947834894) (lf 8121032777) (lf 8121032777)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 138549404860444) (lf 1409392645) (lf 1409392645)) (node (lf 25841409253391) (lf 9297996769550045495326) (lf 25841409253391) (lf 25841409253391)) (node (lf 7969930299079227113608) (lf 8781280757807751200776) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 112434528969722038816768052) (lf 765703199876530214) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 113810124955787) (lf 711652306021744664) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639461) (lf 9297969756748374245422) (lf 3825639461) (lf 3825639461)) (node (lf 729111) (lf 9003074032256896827400) (lf 729111) (lf 729111)) (node (lf 8658067565) (lf 130853695766584) (lf 8658067565) (lf 8658067565))) (node (node (lf 3825410069) (lf 9371810764144247308312) (lf 3825410069) (lf 3825410069)) (node (lf 138001528610987) (lf 9371810780636921724982) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925351) (lf 1044912086343680012) (lf 1925351) (lf 1925351)) (lf 3293461)) (node (node (lf 88859811084653856798556166) (lf 864793387331960860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551866551) (lf 116010289053710) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925227) (lf 6567806583544469602324) (lf 1925227) (lf 1925227)) (lf 3375473))) (node (node (node (lf 2617319431) (lf 864786790463569966) (lf 2617319431) (lf 2617319431)) (node (lf 97318524477583) (lf 9150539910550412492830) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906513037) (lf 738665109437841416) (lf 15906513037) (lf 15906513037)) (node (lf 9150688575524852891828) (lf 8560226090190170095654) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 663567) (lf 7084261376612771282968) (lf 663567) (lf 663567)) (node (lf 134152566636692) (lf 7600923345159537033262) (lf 134152566636692) (lf 134152566636692)) (node (lf 5973385289) (lf 666609714423037964) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186097745982) (lf 1099008063262589036) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 837756402512576650) (lf 783713199668314140) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 483357) (lf 9371900854828492554298) (lf 483357) (lf 483357)) (node (lf 7315693637) (lf 8560226075896518934540) (lf 7315693637) (lf 7315693637)) (lf 3391789)) (node (node (lf 1384489) (lf 1135017065582231580) (lf 1384489) (lf 1384489)) (node (lf 141300197744817) (lf 116010289250342) (lf 141300197744817) (lf 141300197744817)) (node (lf 16980484331) (lf 9003074038853966594068) (lf 16980484331) (lf 16980484331)) (lf 3506553))) (node (node (node (lf 79791760605869319544422404) (lf 1144021519950659638) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8781505959233624260750) (lf 7600869298665473605672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532684431) (lf 8560054936911655288840) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372063017957968363702) (lf 1153018273039646762) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 46732801187861) (lf 9371702677753190219800) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220062870) (lf 9372080992216517935150) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778333) (lf 747674507715854348) (lf 778333) (lf 778333)) (node (lf 70927023808577) (lf 1062977062656868408) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 253981) (lf 900812289282998300) (lf 253981) (lf 253981)) (node (lf 35738356244511) (lf 9372081002112122585152) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892455) (lf 8707610878401625505806) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 128104447402121) (lf 7084306415907579953182) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490495621) (lf 14161412152) (lf 13490495621) (lf 13490495621)) (node (lf 140203773255855) (lf 8560054952304818077732) (lf 140203773255855) (lf 140203773255855)) (lf 878288798956634136)))) (node (node (node (node (lf 1335431) (lf 102265520603164) (lf 1335431) (lf 1335431)) (node (lf 8633913991695749628042) (lf 9150395795362336374814) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754527527676485877828) (lf 5239505895649074839560) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577896691) (lf 7674728330355460833316) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476885643) (lf 927851487487967304) (lf 11476885643) (lf 11476885643)) (node (lf 8929043885775664726162) (lf 9371846801737359360040) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 7674728314962298044424) (lf 1744981) (lf 1744981)) (node (lf 17114833147) (lf 8707908131370195288106) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268893331) (lf 9371765728147973521432) (lf 10268893331) (lf 10268893331)) (node (lf 94300641436780481776877592) (lf 9371873829932193398836) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 2097360) (lf 96766418944012) (lf 2097360) (lf 2097360)) (node (lf 3285391) (lf 8781695128555888640080) (lf 3285391) (lf 3285391))) (node (node (lf 125906229469349) (lf 927840484519739420) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691405495) (lf 950340894631034892) (lf 106115691405495) (lf 106115691405495)) (node (lf 108807751456828358694338600) (lf 9003056021156922195982) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424599))) (node (node (node (lf 4630814725) (lf 810737553727979550) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810447) (lf 7822284265248361283614) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262142083443753096) (lf 792711608869699592) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905641320629) (lf 8781415882289246978086) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 113811198697607) (lf 819738698689249304) (lf 113811198697607) (lf 113811198697607)) (node (lf 3557072917) (lf 7379517380278345973806) (lf 3557072917) (lf 3557072917)) (node (lf 1777875) (lf 6051171644292049518604) (lf 1777875) (lf 1777875)) (node (lf 141304224768237) (lf 936856486444400708) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 84122774184073) (lf 9298059816646293913624) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998078634) (lf 9372080996614564446262) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990891) (lf 1152998479011184652) (lf 1990891) (lf 1990891)) (lf 3195173)) (node (node (lf 96218610196615) (lf 1116994970222805020) (lf 96218610196615) (lf 96218610196615)) (node (lf 105015642808479) (lf 116010289102868) (lf 105015642808479) (lf 105015642808479)) (node (lf 16040960235) (lf 936845489449074708) (lf 16040960235) (lf 16040960235)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 1135014320159031342) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221903) (lf 9372062969021915398174) (lf 131403519221903) (lf 131403519221903)) (node (lf 129756332376204) (lf 6272640657369000624136) (lf 129756332376204) (lf 129756332376204)) (node (lf 8523817079) (lf 9003056034351061729318) (lf 8523817079) (lf 8523817079))) (node (node (lf 1225023080049508360) (lf 9297870665461944008728) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 34638441930791) (lf 9371810776238875213870) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973286937) (lf 6125057699778824273932) (lf 5973286937) (lf 5973286937)) (node (lf 141304358953199) (lf 1062947375842525234) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1946329101) (lf 864777994168942620) (lf 1946329101) (lf 1946329101)) (node (lf 4362510365) (lf 9150485886046581620800) (lf 4362510365) (lf 4362510365)) (node (lf 6778560549) (lf 9003056020057410568204) (lf 6778560549) (lf 6778560549)) (lf 3195187)) (node (node (lf 31338833174537) (lf 1135020364117164060) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441922736) (lf 116010289283114) (lf 140750441922736) (lf 140750441922736)) (node (lf 7449960527) (lf 6272640672762163413028) (lf 7449960527) (lf 7449960527)) (lf 3375485))) (node (node (node (lf 92919001325701) (lf 954870335869190202) (lf 92919001325701) (lf 92919001325701)) (node (lf 12886352046) (lf 9371756729744811786280) (lf 12886352046) (lf 12886352046)) (node (lf 1071971074416623758) (lf 9445498652451324379144) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 66528306077753) (lf 882798990016839722) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83418980840616371656237060) (lf 7379481339386699038744) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772813337) (lf 9150404814656219037748) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728715) (lf 8560036924712169029644) (lf 1728715) (lf 1728715)) (node (lf 8658067521) (lf 7674728344649111994430) (lf 8658067521) (lf 8658067521))) (node (node (lf 237593) (lf 1134999473395925020) (lf 237593) (lf 237593)) (node (lf 69823350956087) (lf 9372062992111659581512) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040927463) (lf 8707628892800135020558) (lf 16040927463) (lf 16040927463)) (lf 3260741)) (node (node (lf 128104984289417) (lf 9150341752166807830558) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630279) (lf 129756533489772) (lf 1630279) (lf 1630279)) (node (lf 1144045712696787118) (lf 855780697230000164) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 878304192119652376)))) (node (node (node (node (lf 1597579) (lf 109962102112284) (lf 1597579) (lf 1597579)) (node (lf 892971) (lf 7822239229252087496734) (lf 892971) (lf 892971)) (node (lf 114912455614601) (lf 6272523563778688778248) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846315699) (lf 8707908128071660404772) (lf 16846315699) (lf 16846315699))) (node (node (lf 237581) (lf 954876383787122766) (lf 237581) (lf 237581)) (node (lf 3825639475) (lf 9150539916047970631720) (lf 3825639475) (lf 3825639475)) (node (lf 102762974708232082422267924) (lf 8781587002582412951560) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114816755) (lf 9003074050948594499626) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671546515) (lf 9150422813661565763608) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 7084387493895012302902) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 1044931879969292300) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 9445795942803289505896) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682362613922) (lf 1144013269854748700) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 106115691372719) (lf 116007872430092) (lf 106115691372719) (lf 106115691372719)) (node (lf 136904835899561) (lf 9445804900524521013262) (lf 136904835899561) (lf 136904835899561)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 900827138461597726) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585039) (lf 7822320294045380313118) (lf 61027123585039) (lf 61027123585039)) (node (lf 1663115) (lf 8707502788712033533960) (lf 1663115) (lf 1663115)) (node (lf 136905641205941) (lf 1062946280223637542) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 927837190347636870) (lf 927825091356753944) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 134702322573477) (lf 9371765740242601426990) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728711) (lf 639588116658765836) (lf 1728711) (lf 1728711)) (node (lf 140754468946164) (lf 1062963873080770640) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 972861642219094152) (lf 9371873814539030609944) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227823600260169882) (lf 9150449853951027707962) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 8707718963693170966540) (lf 1990819) (lf 1990819)) (lf 3211559)) (node (node (lf 100617059360903) (lf 927847081589604380) (lf 100617059360903) (lf 100617059360903)) (node (lf 9371810785588751548590) (lf 950352990869733412) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16846282987) (lf 8707664924895688933396) (lf 16846282987) (lf 16846282987)) (lf 3277173))) (node (node (node (lf 13355835527) (lf 927848737702264884) (lf 13355835527) (lf 13355835527)) (node (lf 105015105904783) (lf 6862972514117985091624) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028331806735) (lf 8560036922513145774088) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114800375) (lf 801737502104109098) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013707411) (lf 6715371531134182948888) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 9298059828740921819182) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 738667308461096972) (lf 16711885013) (lf 16711885013)) (node (lf 1153061709118619838) (lf 936853181466918968) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 105014032031887) (lf 1116979577059786780) (lf 105014032031887) (lf 105014032031887)) (node (lf 434205) (lf 9150512907644345892928) (lf 434205) (lf 434205)) (node (lf 15638241445) (lf 9445795892225754628108) (lf 15638241445) (lf 15638241445)) (lf 3178809)) (node (node (lf 57728185999397) (lf 1144030862041055260) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 950367284923760682) (lf 1630403) (lf 1630403)) (node (lf 7449731119) (lf 8560036937906308562980) (lf 7449731119) (lf 7449731119)) (lf 3359103))) (node (node (node (lf 900803497552822404) (lf 900825489529700416) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 32439284441139) (lf 7084387486198430908456) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 1044931879700856840) (lf 5436465225) (lf 5436465225)) (node (lf 113643491687329514818043960) (lf 1071950177184972842) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 117108257235077) (lf 9297942723055982067736) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524816023607) (lf 9297996781644673400884) (lf 66524816023607) (lf 66524816023607)) (node (lf 1663131) (lf 9445480640251838119948) (lf 1663131) (lf 1663131)) (node (lf 17249067257) (lf 8781587032269226901566) (lf 17249067257) (lf 17249067257))) (node (node (lf 303139) (lf 837765192095219740) (lf 303139) (lf 303139)) (node (lf 34638576148527) (lf 9298276022413756923988) (lf 34638576148527) (lf 34638576148527)) (node (lf 16577847527) (lf 1071953477867782158) (lf 16577847527) (lf 16577847527)) (lf 3457353)) (node (node (lf 1044928033423917192) (lf 6715398556030482104350) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13490512007) (lf 127557509644344) (lf 13490512007) (lf 13490512007)) (node (lf 7449976913) (lf 1062946280089419812) (lf 7449976913) (lf 7449976913)) (lf 927848735823216664))))))
set_option maxRecDepth 524288 in
private def p25827 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3166228c8701b215cc0c08b8f0426083c29c85c70b860c7c1968c9f05061d5c389873f035a10dc11e804d1876009407284c702c211c406247698086012c22d431981ea32842b48c5d030215346228c89030e2e3c18c8c6d043a30a402181a1034a07cc15f8c9b190e15cc06c82d5064a0a0c3ab87130e7e073c117876918760f1438b476981ea32840c38569043a30a402181a5057e321c1928c5d0302322416a854d188a036414187570e261cfc0d081f3193615cc3b4867919460f3c38b8f568ed303d4650856918ba06042a68c451912061c10e8c290086069415f8c8701b20b5419282830e930c543aa87d30ebd0c662de82470ba6084410986b9065a30e207acc5d0a9a3114644818701ea0b5c6478319193607cc2af8f5f0342325c01384991ed20f3c13d431999120b5c64781810ae6076418c86ab0d621ab464e8ca30aca0f3c2e985af0b6e16f464f8c6d04621c5c61d8089045e1cfc389874906a2082238bc25304ed0c6664486770a8e153462281d90ae60c642cb84090c5a18cc3df87170eee188c2a68c450ed2325c1ed803507d11da62a68b8f07ba012c2b58f708c5b125c24c8c970c270f74025856b07e90c6664486770a8e0b5c6478f65190e153462281870f461e9438787130e7a1cac3b487bd0c6618b424c8613192e0c6464e8227043e17ec6148c6d193e023c19482470bf10c6616884511852055c18c8367063e087414d8c6d00361cbe2de82148633055c0178c8903b215cc0c083c505fa03c400281af045609da07acc5d0a9a3114644872f039e07cc64d85470cee15cc07a84970932325c1ee804b0ad60fd420485970f4e1c5c3b1831881eb317439781f3193615cc64486770a8e073c311854d188a2e3c6358c9707ba012c2b580f50b2e10247b8c3f509b6129207ac6770a8e06043d187a50f4e1c3c38987170e7a1cac3de8763086e18cc18a8001000a0d7407a4c6b8a9a311401a83e307b61cbc0f98c9b0ae6322433b8547039e06047b8870f0e7a06b418c87610e261dd43de83e718d618ca18cc319191131ae3558c6b0d623272635c5650ba616dc2de8c6a9ee30f6c2a38f728e5f15346228c891ebe325c1ed8553006a12647b88c9b0cee1cbc39e870f1ee71dcc1f4472f991207642b98181035a10dc11580050e5d1d9679880f28e5f31146448273078a0c54798876501e61c6638c872e9ed715346228c2902ae325c24c8623030e3daa7b8cf5f030e157c0d0804308b63d7c64b854d188a12642af8f65190e061c0cf81a1008630a40ab800b0c463dae5c78f6b1edf08746364f6d8fa61d1a7b5c5bd042a0a2425489a69ed3154c1ed8c8919461ab433a86330f7e1c5c3bb83e89ecb06042a68c451912036430a82d5050e1d5438787730f763d947af8c9707b6154c01a84990c5e0f9c3388677081216ac64d4f6599120b540c086150a9a311406c82870eaa1c3c3af81cf03e6326c33b83199e620c622a6cc89030e011c2a68c9d0aca06840d281cf03ca07cc14e82bd0586317464d8c87194206042b982d50a8e18547b586ab0ba616dc2de8c9f18da08c419281ad050a3d8639f87d50ead15360238c89030e3d846148f65053a0af41618c8719421ac40c286150a9a3dac0d085250a4e157c64d86770c5a1eec387873d0eaa3da462e8f6d050a0c7c1928c6d011e08527b6c2d105a6071c1268c8e9ed306140ec82d51ed13dae30a81851ed632227b2cf611852011c0c381a50ad6172c050809108a53d867b28c89053a0af41618c8719421ac40c286150a9a3d847af8f6b839e07940f98c5d19360b5433b862d0f761c3c39e87551ed310dc00282869ec302747b04f678392004c1094f65813a172c0238187034a15ac22d4f63897a0bba7b0c5cb08b516c630d82988443011c62280431852009c006800b07b6061c29385290a8a157c2b285690336326c64e8ca109320fa43b9870f0e7a1e842d8822118d916c6109822b049609241228c9f187631742d8857100a2060429181b30c2a0b4414b8c869ebf061c025856b03413d7602180a09eb7171c04c82149eb3186c14c800d03493d5e1178c3a9e5730ec64f80950b86084a792c293052a003429481a49e43136c289422f8306014411781ae992b15dc2d240c38aba1692060c0c10026030a2fecf21192a3c742fe8f249e4332547904f27809e15cc0d74c95992a18142fd8f2a992b3c9c3008f28988308040fc855f0b4930e604c8502847f02542de8216846730e411f8c41046631ca11fc23f046a30d261ccc69187208dc64a45ad8b5a27c42c88a4099331f343bfc7b70efd31ae6358231193e104464c4c6b98da104463545ad8b26163c4fb45ab8b5a14942d54f55891e136c2654f53890e10ec2394f51811e02827a7c25d1e9b170c2fa4ba19742132a7a5c5c504253d2619e8f478d4e1a942a14f45828e009221bc573036110c621b84b908613d0e11580a51e8517062e085bf0a053d0e46580a911a53d0627581408f131f6c3c7471b8e361e2279fc3fb087612242394f3d8d461b8279dc69d0d853ce662c8c7903b231fa2fcc5c3042d17de2fc852f0bed0cde27681408287171c2814139828612f409c4335866e140419a4f378ab6169279ac5cf0ba2150a799c14902c913be26c83030cf912ae24684ab09de1272798cc45025e3222797c08d0122140a796c0df052d) (q (ReplayFast.packedGroup 6 0x13b409e4f8985ee0b6a7c3c3a11f0b04940b24f8389da1d523d3c6e70f4d1d763b8875c9f0316f41094f6f8fc21f7a7b5c663024a327e14482ea98bb137c62e4c978fb61f6262ec7090a291f0e38487a68f7b13b43ac47bb875a0494799474b89ca1d2a3d3c4e50a291d9627685148eb3046409e47578aee1b723aac11d02791d2e38185148e8304647994587828e05922c2c5870b0a132a39ec5c30be51a3633586de8b6b06242c3868c8113022463e451f8eca0e4a193c0411e5e02820d9c5590b4d02260038c51036602242ab8551192e32742288223185106ce0d98c9f04963dba0d9cb8f190e3e0464783210456001c628817f064e317428d8b8f190e3e0464782d90b6a31b41248c3b00a206cc39f87d50eae147c3d34327848a09443aa8c6c81133e046478b8f190e1cf43dd8f81191e08ac5c78c87000e31440bf8759193e092c128825718da317461d832700a20224104874b0f861d043de81aa8eb314747c08c8f04562e3c643800718a205fc2ba8c5d048a093c6368c3b064e0224104874b0f861d643d3c7a705091cf639e8c9d000e089462847bf8082028239ec7bf1f02323c1158b8f190e001c628817f06420a9c10c8c6d0492091461d8c5d00a20b640d9873d0e821f4c3e187350ed6064c7b581cf04f53e067c08f6f9ede31b27c0c24718f93dfe22484709efb160c2f94f7b812e140a7b4c2470b7a08423e0c18d0f813c961998f60971f3c947b48c29000e31445c78f6f18da0cc419982251ec232723a6c76d0f5a1d327b5c3c51ed53de6276813e9eef095c13b4f25831a001c7928c509eeb132409f4a5f89da197c34445b1831a16c252ec24f0afa07b43164a5b94ba296c1448a5e9ee702ec02d84ca9ee305bc45d45b181be0b042d845a38cc613a42d186889ecf02547b34f6f800e08646284f6b82b60e4a7b4c007044631427b3c24904253d962a687349ec311242814f5987fa10d27abc1d518b93cc606f8f2b80820412792c223043208946148c6d193a1cbe047872e99430ffc0124c6b831a14bc29b81cd002a0a6a3e0c01300360734298829a8f7f001c62880370062325c2288c288f7b074464447bb85a632223d3c2a119111a3603181ca800f001c63e46858d0a12ec34647698b6e174a3b3c14d029600923b2c17106251d562da8c9e8e8f14dc2f9473382960ce2394c18105aa0a1238ec5650ba51c662e2850287d30f6c2a9849907d11c5622285028e271f4c3aa47118e3a1cca387c7190f811c3602f84ca8c67018c265462f8aee16a2316c05d039116ce0c38f248a9b1f4c39e4521830e012c2b581a288df1c543a0436787be017c2378581080d0c5e2dc85bb0a05070e2db85f282c30f8428140f58a8600940e18543004a19b4062c12705dd021e0c385690c3606940068296800f32242a68c450562031418c8c6d03ca021c647824d030e001c0d08043043a30a2043c0c506ce07940b08317010d001e2a68c450ad2328406281e51ebe157c218862d1912326c33b85450a4a0c646368367192e00d41ed8187038e0724026805d1876022407a8323191e0b7c64380d90c2a001c31785210e1903d6168854d188a15a465080c503ca3d7c2af84310c5a322464d86770a8a0d9c0b08087191e0b7c07a431983ca061c1228319034214942938f6686cf07940b08187030606146368c87048a0c640d085250a4e071c14482208633002400581c90a5e084a18bc1e5030e0c7c1918c6d048a0884107852700160682110c245042105867af8c97030e067c110819c810f153462280c503ca3d7c64b8319194212642a98c89030e05840058013010e0684292855f0aca072464d8c9d0456091433b8c6d0b6608243a3870f0f761ac431941618a9a03140f28f5f192e0c646508c89030e0d9c02181a10abe159464d8c9d0cee058418b40f5990e185407a862f0eaa14863e987ba862f311424c855319120f1c35886330f7a1c4c3b08f31062d05862b28c9d0a4a03140f2818705a2071c122816086cf03140f28f5f030e30a41b382d108b615940d08009038a09147b743678a9a03140f28f5f192e0c6465083671ed6116a1b3cc451942126401a8c8701b203d43aa870f0e521d9218cc0c503ca061c2b481a10016010c6148227043a327463685bd048a084a07ac0d9050503160628c8f01ea32842b4818706320c7c1908c87057e3d6218cc18718ba0314647852118da1da464483c705ae03d465085690302153462287111852055c18c87a70496092464f8c3b0aea01440d9873d0e1e1d9c1b382270d56327421bc5bd0ba50c6662e8c89018a323c16b80f5194215a40c0854d188a061c00580950342069461d81cf03e60afc0288c9b190e10dc06c83188f4f061c10985bd044e32723b4c22b047608e4795471198ba32240628c8f05ae03d465085690302153462281870086023c0d081a5039e07cc15f8c9b190e15cc06c82830eae1c4c39f81ad045608ec10985c3193d148664480c5191e317416b80f5194215a40c0854d188a061c1168323043a30a402181a1034a073c0f982bf1936321c2b980d9035a0c667b08282818b0c6464e80c502c3087c63640c581ea328418c856918ba06042a68c451912061c1238769034206940e781f3057e326c64380d905aa03140438095011e30ec6148051005e10dc39f87130e221d5c0038521050d) (ReplayFast.packedGroup 6 0x28c1b48168a10f105c64c867aa0f7101c2654fc589ce04f23e7cfc50cf504463f087970832044483d479b8f361f3a842c55b1e6e14c4325508382360202840c08b014141fe17c867ca0fb1a8c372507b80ce050283cc3fb08e141de08e81409faf1e643f08fd69e9b098c7a64f7589763dd283ac0450ace0fd2839c3f50ac6115a059c16b015b02b405980248e5716547f640f181e21cac3b0459f8b3e150a838c43b08f141be2648140a0db04640a0506b9ede1e0434885db0d9612c4232506980ae07ea803c6fb200d13162628478a0cf0eec0b24fd59faa12723c8c7910d651fa628681130cb61e6c3f486caa0cb11847df86caa0c7138c289506189fa116282fc1bd0cda162282ec03f00fd416e33583bb0dc941663798691209f195c8275057876a415635186dea0a73fdc28150518bba1b3a827c5db0d954136229804507e9412e7b7877aa0930edc80a50478cce0a34310504589ea1b2a821c20b067512d625a877f0831410626d85108d4f1a9c7a7503f8d22195c365503d8666140a81dc03b00fd40e600d8104a06f00e422a50358ab63cdc819c5310c9140c6009807e9fd70c0c7f5502f8ac2174a816c43d0a0540ae26384728f93049c3e4502989ca1c0c2885027825a32323dcc4651f7e1b3a38dc71b0f713f461fc8fd0a04b047c01250238cae408634886cca03f058c0a483bea03b10ec238465387f21192326c6530a52193280dc11f01c917062e085f4a0331a5c37050178d2a1b3280ac1b505dd03160dd80c49faf3f5c33d5013809615ac0d24fd78962105a7d3c6970db93dc614482e69ed317741c686d09e4f06d417347db8882140a3eac6630d111f4e01d803f09451f2e02c84ca8f93048401247ad8dda3f5a3d5c1251f4d1e3e376878e8f4305c47b8479f83163da23cec1db1e4d08860c48220835706040d54287830a0a1a142c18505090a0e0c28282835f06040d741ad830206b2104c18304110f961ed83e487cf0f6c1f3449f891a127a24ec48d0939126e246849a8d9b143436646cf8a1a1b3a365c50d0d951196285846488c3142c23044638a16118a0c9c17f03251e6e3cf879a8eeb1f543ba472b8faa1caa39bc7d50e6d1e5e3e587968f331f2c3e4474f8fb61d3a3b7c76f0f551de63b787788e431e74390476d8f5a1db23b1c7ad0ec51cb63d6872c8a471f4c3d08522896b1e6425a47978f2e12d23cdc79b096913762b981b1830206c21f5c4dd07d53d9e08c81648da3143436844ef8cb213ba042c18d01090fa601a83e89e9f062c7b3462d831218b211fc18b047d021e15f80869e97160c7a74c8783163d2a2fcc18b0bf106960c381a48347061c0d143f587ba0fd2310c4930c41039624a80e4833f061c0cf41a1830e06820cec1870339072e0c481ca839b06240e6420f8316083a0e4c1890391071e0c481c6838b06240e244a9891e12a2251c48f0945129e24784a6880f0f7c20342178316085a108c18b042108560c582148427062c1094c51800e31425c7cb8f190d0a660c682988537063414d4297831a0a5a149c18d05250a560c682949e5b06347965001823a0cda7cdc4e3200119963328f9a8e5f062c3974a5d831229727adc18b1eb54046271851487fb0ff4265500f8876115a806c1490762059a805cfc30cf9402601c807c8eaf19a43ab50078d2e1a327f2c4c902792fe624c8bf88fbb1224289477d9fca1df23c8c7910fb940163738514a007047409f50018916144a7ffc431085e156c2bd85a69ffb131c21a4ffb88763fe624384529f53061c7d44ff78d361a642a14ff58a021b0a3f0c7cb0ef91f7e34087c50fc214343ef86cc9fe7198c31e86869fe31a5428683830cb61b327f7c6fb0ee13fb61808feb8cb21a02252c4e109491a361dd868c9fd30fe420c4fe78c221f247f2c7cb0f653f8e0c382c69fbf0b1c7ef82c8894b19142524fe1829a10fc2814fdf808e06823c8c79f0f211dc627385148e4f1dc4393405f80be02fa3c0c7e10f013f7634e863d0d7d3f6e2bb85f09f1b1a747c64fd9807202827ebc50d0cae3f5a7c0c18b1f013f5e2ee860f0da21ede7b787ae895f12bc25682dc87d7123c1f547b58f6e1ed279cc3b50e8138f671e81e31e711d4e3b887528fb31f9c3a8c7b70ea10ba617487d89fab3f1433e4fd3829205aa7e8c58f08313f3e21d85029f9b13fc22c478f8a0a1e3a174c7db0f8d0b9e17384c905d11e3e3488657091a1344312878e9f97138409e4fc98dfa3ef27e3c46b01810ebe1d78c9e8f1f12743c787910fb61e7c3e387e30fba19ec36585fb0d653f163c487c68bcb17947e04fc39ede1f123cac7e10f2a12d27e0c6650cd2150a7dfc7e70f0f1edc3c34fbd8d2e1b7a7ddc62305913ee62688509091a18940a9849c9f6f1c1c28a4fb5876a3cca7d9c6fb0a291296247810109493ec626a858f0d013ebe79780249f5b1a6435f4fab8cc61a1a7d4c55f033d1d9638487649f4f0e847c38587028a00927d2c39b1e653e8e0a381628eb7140435f46618f961d6a32ec6610cba150a7d0c69d0d7d3e7e1d486df0a0205927cec6a10d3e150a7cdc4930d3e18827ccc6a3076a1b92250c48f09490fae1f584a09f2f15642e94f95891e1282042c0df0525020e041800901093e4e2bb8f918ab216a22f5c5e50bd6150a37fc4e50dfe14527c7c28906693e3614483389f17))) (q (ReplayFast.packedGroup 6 0xdc451250c98cae4322835c6eb20d5446e1bb911a8e530a943944f698cb63da208fc11f02c53fae26c8fea8f4305d43d046cd8dde1b3209bc055026d436601e90d89f571c247d55067824a419a7c6c3ad1f191e3e286878ea32304647d2518f89b6128a8c6c4e71f6d103e161840e8d9b1a541b886cc8ccb0a44332518b823a3f128c4c5db08c21b3a366c6570d990ebe33583aea30f0b3c162861b0c9146060a4915ca2f705240b151778e0a45d631e86c4a2e314cc29585a69b431f8c64b86b29b3b45ac1ee853d0a561f0c6ce86490c96136c8ba84a29b3b1f0c8b58539003e14cc00c815922ee02f48b9917b0de646040b78825014e36843808d9d22e1461638087709b3b17c42ed8d9ca2ef45dc8c1c3dd07c23fe28c0c3dd22fa18940b78828a2ff0e7c136517d89b63e528bdc16f106145e61ee853d0a5613842518f950202192a8bbc52b22d614e42e951758202459a8b9c16f105945c60b788348f2318943c8516580f645928b7c5f308f145b60f881a09b2b176c0538d94a2d71c1c3b89166a2d3200c2c787fca2cf05bc0b887eca2cb0f741ef84eb086543ee85c8f4099c7338c87d5163831e08946875161865a140a8afc69d0d81457634e8502a2b707cc7ef515983e644f28abc4df09454556276849107be198c08e84ca9c8b07cc3424c59811e08523bec47d1fd21df430847918a0a1e4424e459f98b239146fe459b8b36167a886c5cd0c19170e04a85c32219043e26c810f1fd5454e1e89151811e3e041cc872ea29f004c050514d8bb627ca8a5c57d03ca157c0d08009039145260f981a0a28f0af419c51458152292a8a1c18d03160cf23cec1810f39450602b807ca1df010c877513f811e083a89ec55f2277010c0d051398afa071a0fac55f03ea44de01e81a0a26b07dc13d51338afa06ca898c16d108d44be1cf83d0a25b15f40e5512b80ae014c1355119a23228f2894c389163d449e2ed8ae4a24b01740e25123814e2b3a890c03b0101447e02b81c89ecb015c0e241af9eca06ba88ec37d06ee0dc450d511b871e0e0c513511987022d0a88bc583039108f602781b0835f014411e8575035d4456546835314fd444e02980bc8c5b160c3164137826e036a888c09504b6084a887c5bd1e9d44361318212a2171de43914dbda21636f415b8e04a2170aa41538da4a213178436750238cae1bb436544258dd2408a01fc4250aba00fc1fa510781ba024c01250518d2a4142882c125074205a27ebc4d50b1e3f5a394c6150e51440e2c788208cfb195c33e4ddf9c8a382c6ef81d718a5391672281d103ba317a722cc8b03a63912880c4090b4943fe2c8896e9bb3163c5364c599bb207840ea8c589bb337646264e039c06088c6934e019c02088c69250fd9bfa08647344de79a3e088c6fe4d038ba21b0266eccdd0432088c6814cdd9bce087466e4ce3843a086467150fb9a16088c6f650f9859e37c606f829a9a1f343c10e82231be1343e687821919cd43de005801b020d43d60048015020d43ce8798e8b043a34fa879c21f044e341a878c1970c860b1a6fbce63043237da877c565034143b619083251d1143ae2438510a1d315a40cf50e7a142169a872c0430339438e00780a0a1c3376c72390c119dd437e24c8e76a1bb092c2e18210a1b701dc03880249bb3076c6ec50d983e206727e4cfc909763eda86bc01b021943562b2819e9f3b136c28a46a782920ce419a86a702cd1b8637086e30cd23e7280bc657202d02be05a80af0049434e02384a8a19b011c02584a289eb06340c5833510b1118627a84608acf136c866861b1e5a159a868c61b219f158432550cb89b63e5486584a08acf192c2b384a2a19b12847ca80df2197012408241b983721622864c6e90d2219f633e8fc30d95431e29785a4a18b163c7914f45a16e05a40b381231e89430e7e086e2a183010c85750bf811602fa2f2c6df0bca1b8285ec39b02920ce285dc14902cd42e625e84c7086542de0a2811f02c942d632d82daa037051480d50b38736059a858c11f1f4942ae39087a8a04b1a7419c4f098de63c227cfc61f052d2cde0919024920f05b452747c78e021f1a3e8c6590cae26b23e3c515097612f47cf479b8f361a0225ac50b07f212d23cac0b902cd1e4e28583f90f351cc632c90aa8e23196432b8b368cff12f428a4129825208641118d008253336c10e8de481b7036c09444aba142169424fc5310c9d109e692821d1cd9103e023840d8ad20692205c58f120d04d6246840b0f1a1e4c3c487950e221f1c09a840f0cfd102e24684ab093e103409a87310e221e543e8840a881b103420a87950f8a19fa20ec427083a132a2bdc57b0af2132a509c47304ce11c2483c90702e2284a850c55b214142be2b281a4942f24240b88a16a15b242c0b88a18a0171a4480586cc9667195c32c8b328fd70ce464383348ebb1d743f550ab89a218942828fd4821f3f0c7f84109821e003408450a98c4a19f2853c00b00fd3eae2728faaa14b177436850a38bba183a850c5590d89427e2de871ca13b186c327509b811e084a84cc5690c91102e205867ea0a30e1c82850979f3a1b7264fc4bd09760e5c64f4f8d82923e3284ac0430349424e03a8079004916862ce85a10a85424613883d2a11f1a8c19c508d8bd2178c2a1508b828e02bc0b150898bb61a447b7906b0d9e) (q (ReplayFast.packedGroup 6 0x1c3c31852ab802a006c05f4a7194ea29cc53b878f14e14aa62ed84b0a54f061c0c481f883f7080c0fd805703990a1e2a68713047a1474143510ba2160f92952c165220f050409e80530076441a870ce2f043e086410e90e0a54702541074ed59d9619dc76a52a18232014c0a0511d89c203fc88e41a38586068a94ac5490f3a0f943ba873ea5274a54949529f87061f7a94ec5c504293b6694e8e07055e3b6294ec29f054e383a258c7811ede12c294dc3a107a94a663808f9c880711c423a840301754a5e2768686a52b08941118d20a52737fc1138cdaa523161483d528f8d2e1bec35f42dd8cb60b72946c5c504214a2e06e8104a513123c2498650a50f0dec85250458232407c94244b188ca118c2589044a50b04640b452838d461b72940c41507c917e619485f89b4b371415c8da48b8f171c1095099a1320b2293fc14107a2015c0f581c8a4fb1c041ea527b82024812774d06518d713c40884b23823a198c7744a258bb62d0a3e0cb231449047e0a2811e842f0b7c12c83290f8231ac10b411189aa044209ac4d7026949e6240860e895712ac84250898dd642222b1c56308a949de15f861b0ca12a060348a80a4eb029c0528ae2a4e717b423c507d876641f2938c5690ca149be2cd8202a4db011c0d2526b80d62a4a934c49509260a5a8c4c6d109624622933c5db15c5499634886cea4c7100423952619e7e095c83c44a189be128292fc5d520f149761c28b1ea4b710fc04d5047a08e18e42a18643208d05862488160a37708747375099a1320b121d5c1bf075541fe0c691ba8eef18a483f472d8e5a1dda8d2c1b723490fce1f984a29eff113c7bf40b7816202da92cc7750f4912ce2598464a4af189433d441980da106283cc43b090a41e292ac3b30bc9494e33583a30dc5326e64d8e1903a6393a3e7c7cf09393ebe261811b1f5d4946581834b1675410e3b3904300493fb62c88feca49f176c4df524d81d61272925c0df008e043235ec75723f63cdc35e522785fe0c3c45b437586ea489a924c4b908e541be25d906ea48f0dbc1be89ba8fbf195c3ef5245808e0672823d0471e6a1b0a072c0f901c9490e1ba837d13592c8e1be8b2291b73ecc25d8fbc8157236c05588e6a48306340c58334a47f19143614fb98fc61e247dc471b8bbe1c6a91ec041020d48ee0338fe88ac7158c2e951b58d22195c8da479b89b20c0c32c879aa47325b49008992a46f14bc2e952358a76174a31dc63b208d48ce0298024a1531344854472b89aa1caa918c5d5232948be015819281cb052c0725073a0e61152916c4b91ea548ae03b80fd027148a60538ae4a44f0de45595225898e0502911c05d01750ee60da866b07720bba910c70b0ee1465624391952039487e2438512a43b121c90dc4e70a250fc61f8917ca4330d5c4dc471b8c1e1c6c23249318902120c498521786ce132a894c38f225148562c8858f150d484e5928301150d360e6938c85018e360a1fec66d07f9483e052920ea423190c31c85428fb31f64120520f814e23e2906c6230cf5482e27184890a2148267908928a40f163c7f5520589b61282901c4e307f612242174ca187be3282900c1b5075547fe2b18559085947f63488693168547ee2ac85a4a3f30b3c2b09186a3ef190c31c85eaa3eb0adc70751f38b0a072a8f8c5330a7a19bc8d651ef8a5614cc2d251ed8af616928b7c53307be14e41f0916e9fab13447ea51eb83e247228f4c11d05dd479e12c81faa3cb014c05d466785de0b9c3338298a1cf1d5c87351e38a4e14bc2d341a3808e068a11fc25f047d478602390aea1f343e416351df811602ea8eec5270a521aa28edc0df0531071e2c787ac838b07140e380610b093c163e28f6f1ed1365e782815b1b2d47662de821494f7080c2d08a7aa04f311c81351d78dfa470a78cc58f1e3129ee10181f90afa3cda48ac91506220c0c53d51bf8e0246fa6ecc5911bb1472e06f83388f23472c3c851d584e20f428e9c17111dd119e2338502922b23a41808914a3a3186435451cf8a4e14dc3254da18d2236828e6c5270a6e19228e5c6930d222a128e4c5692275311e0978133188d048617382ef02420a626d0cda10849409e8138dc287ff0ffc21a51c78b7a08428e2c5610c91470e34b86c0816f02dc01251c1873a3cf2834d06904053d8e25d8f62a0d341a403f51bf873a0f528d7d1af1d2d41561ce9054a0ff196483f51bd80ae020261cc6a318720cea8ddc187058946e61d38fc8a23b1f4c09d4b2386ea0dbc5914a25a23a289451851b78012002c05d4fe79fce1a021d5c3ab1ee13ef637d8fbca36b19ec174c2e90d6546ce047802488ef144c25c84769d3f37fc10c8e6a9c4f3a7c10c8e26a363196432b8b2e9aef35a410c8d76a35f39f433b8e9ea35b0f7c24884caa357094412686e481cb0a3c07251a9896e130c09d4d259a4a126466640e5822e03926fccdf9044a3ae28d3c4b7098604f27f2c4bb1fc9469608d80649dd306340c482ec9d530f341e48ea89b8f3bd46e384991dd128961b78a24904f00e40404815904e20a40124813902a204c01250ff8b1e43fa3c8c4d10f21468e16782c50c360a6a8d0c3b11e65467e33f8168a33b195c34a85db20c91f7627187dca33705a425e8512a3330dc41b589aca32f04941db8168a32b12e428951938b22163c4724a2586d6) (ReplayFast.packedGroup 6 0x2aec4788517202e163c03587e50f321f847f48487157123e64798ff10fca1e6432d88ff258e23e44798695074a261c3a5870715b22abe2438516930f04ac93348ff91e63fc43f387b50fca1f843cc865b0fbe133c1d28987155e163c33d862311fe4634273906d00ce120c7f4921f15c923fe2c788ff0e0e1b1424185cb0c212abe55788fd0e9623fa557d18d155b1f0c575498791e63fc43f287990cb61f7c47d88f991e60d4c1d288f891f7133c2c7925691f31f0c4c447df882e23cc1d287df11f646345748353130d1f7e0bb8986882f23cc1d283a909b63edc20b8aef0fbe24040bb898c8fbf0e941d481191f8a04041a68ab0882f3e7437384db1f6e317447983a1074a0da434a8417157a2bac32d8ff109aa163c3f287df0f320be4181867b155e49ec47f441791e61a5462e83a1074a0da420b83a511f223f408c8fc5020226241a58aac91f30e9420dc1771311105e7ce86e71e4211ec26d842509aa195c2c787e50fbe1e643f0867b0c4645f41f1841708360fe4033906d11f201ac47848f98606121c47c48f387360e841d283a906d22acc565865b26361b9c383870915922b1c81087e50f323e6c561858f1f6213547f582f90cf623cc553862502323f2c562531b87360e9428a84e711e605dc4bf4ae395c64c6a98ec6e906062fb298dc8b306a623fa571d26702ee26244be84d906062b8a933c98b02ee23fa7e5c1011f95305608087bc95c7263498c898695bb1f0c7cd8adc95b30ea41d285f707422aec5758ae324ce3edc3838c15099a138c3f483f915b92ae655c920715b13f7e7f18fdea6331ba45f65317823204347c547eb8fd6084c29b8296a5771c1431e91770d0a4aec8ad83d8a62b139c0a0531382aa054c668427f8cb609fc7f853118b1e3bc2987cfb7097a3e9246dc3b511b51af634b86bc87df10d421883ef19413fce38184e51fe511861fc847d0bb611848114f89876e161a3aec4ff08a509fe3ae811304fe3e22253c101094d4c3608084a0a3133dbc3c085db0902462293dc62324f54c2e05c900ca52303ac3c75049824a198c82450cda19a1032319c63325214c2612492a28287050c19f5149823605026f8cdf105360b3c0069148a2b7456c1635281805a4a02983c01f0046053c0b05305a1aa43a436253038dce1dc2201c15f0126100c060511784a2445a980c4e11f294a5601c9080850f1054016929481b3036414343e9809e15cc0ed81b081ef0fa401a849901ed4bfe3bc872300dd442e885806ea5fb09547d3516d807a45b2855c5370ca11cb62cb90ab00dd03de39680f6a5f7102403f52f9849e488a869c04b21a54bde833850120b54bd659b84ca85bb196c330879705ba0fdc0d38588a0170fe45f7c47f08c91ee62f087b88ea71d4c3c544af8cc212ba5f6c6250cae402a5e7cbef17da0b545e7475989ce1d62979c3b10e8140f6198903ca49b141c92644a18c821282978c7070a2d4bbe03b813ea5db00f409c4a8588d617da4f6c9ed070a0e1c4fd49ed93da0e4454245878232161a0d1c56903454bae0c6818905cd4a062a492809d1b052435183b50675147628e81b0884312e426384bf0af607dc21085a89b17362c6ee81db1935362e0c781e1193530ee61d8d8a9b131bbc32b86d0987730ec20a8d8898db3a3420a8c6c9c2f105470b52e9877a02e437284fd0a0211e4263816a9fab18a47ea52e7a4d23cb430f8502a5cb49a428152e3822e03e47c552cd85120e5c7b892cd06694b867ad85bd1ef6085296fc6450e0e4b76820917d08961b1296dc5910c1d4b6638383d49a4706340c5833e990716ac0fb81389437015c89049ff8232058a38dc0a90e35189e0658c8086e7348c0688c8286df0dbc52a862b149d0dbe313862914a10dae1b7836b14360db44ff436b86d60dcc50052d781960324610437582361f2a1b7c36f06e948de2929236a5ab473481752d3883e0164203522f8aaa48ba61bcc3701a232f21c0cac114060e0455a4faf822e3eba233c15f08cd4966241858f1d793dae1d68f6aa3eb045c14d50e7801a0a6a702c39b07420a6a6d2c69721cd0aee6d282bb23e90ae615c8e0485570aac76c4fa983e63ea27e4c39d1f910f9e0148547082a12641f392590b2d4b469688e1b0a9e385a968c5570aa23c2a967c11922f54b3616392cb86320f42964c39705120cd47b8824507a14b1e1818fb0a58b12ec28a52c389ca1c248bb863d25761a1a960c3a507a1441e092839f1ece0f440b49107049e12ec17752bfa05a150a952c48708ed161e2738469a54a4a1202fc4e7024a19ac1dd9067250a161c27d8513099611a402f46878d7e1a1434385791fed4af67e08fa6a57718fc95cc5590d094ade34886eb0d954ad6109839904294ace22884a884cf1b6413385f68abb15741fa441d883a16aa958c5b50396018426541af835e064a80fd01f0785381e04681629b8305bc4de42a98026002c04042a785520adc15c82a71b810aa695882a90576381a958cda30556369a957c013001601f2687cd0f044e087c66c461d8c2e187416652ad8a96064a143c2d5050d420e0e8819280e713ac650802500e610ba3cac3a50f292a0e1d48fc889633dbc3c085db0962056c8c449f792ea05ec0bb816f151623ac4fb918d23222a84541835312e91c3e29882988c6304f4841813881e7036424c861501e6)))) (q (q (ReplayFast.packedGroup 6 0x210c1ce8847231a298a1cec3dd1082210c8be918f0a7a14ac33e86710d56192c160841b1072202c284810b073a1f8c424439d8a7214cc1ce87010d260cd41e9824b0be91f8e37986710d5645e43f784d907ba45f431183e10cae1a4482c87e30fca325c3cc86b30cf6172c2c78453091620fa420c80b108a21044234845892e202c20d88390cfa19c408580110a72008c299918d0e0e3f240839011109203ae2f886ed01d5210633e841b1072042c8df88491f724162349c701238119f634987c30cfa210441ec80b02f620f2420c17511e61f0c349482987c212448ae48038bb61bc4368467d9006106c33e880f82f6206233ec67d02f623fa401c6930f86207420d88730cfa05dc3fd479b8bb6196c36546cd8b263fa2349c6cd0d251d960a490b28d9b1b348b988448d9b106c43c867d803e006496792f3017d106e3b2841b0d9a19f48c68693900605dc416467d8eca106c4558353105910be27583dd07be10b4217807b22e1106e366841b26060c7c37986ed0cfa20c440788348cfb1bb418f867d101e05dc403467d8dda1bcc40288ad0f8e44c220dc6cd0eca042c0088023003e006420d86930cfa13643cd881514c64a6441883dd22fa188c26d88350cae41643f287990a2619ec2459102904b0e84092816905ce0f4412780be8f37042c366841b0eca1a4c0bb867c8d2746348bc88a70d2622a42ed90590fce1ed47cd88a111311a4e3e388968cfb20043f68a6306a6201220dc825083619f41a987ec8cfb125c29e87650a56106c35586490c4a1a4c0088023104a041c26886cd02160d4c3cd88290e0220d42ed812f0cf91e6e312878f1baa1c0441a441b904a1b343b28841083605dc402441b8022125c0118825020e1b343b2831f021614e42998707101e17c420d80eba3de214c075880722d21e6a429cdcd1ba6163c2ed889c908320c438388298fda004400c901123de20848818900904b1b348c6810b104a20a445688690bb6413c3f387b51f36228444d4829a31a1f1c6ce8846904b1b341a99185106a1e3c0738d9d1f8a0464405480f950623c21d4c3a91ecd1b3641286cd1146042c0bd8347106223fc24086f91fde20d41b891890bb61ebc96d860f101e162c8b248258eca20a445148138de220923cdc5db1e451b363b288a302161b34420885311f21be48f7831f0a160044011801f00321a5c37d93070d1a2aac41091030fda204c1fc8c0f02261e6a555c6fb0df205e48b487f505fe3bc2531c3dd0022008c8c7917d0c8a041247cc8f9105921061a38fef10811b3645187650d9a20a60bd882c8d9b228c08586cd1051261e0bc8806920301fc0358caa8d9b1b343f387b50bb61be4450817b104123fe0be87ec91f305e440148f382de2072478c697260d22968c7840f22f9228e4518875103a3fbc1a988909147042c3b2888d112a1bb42ed869520461f9c3da88a111020f7400883e1003e122c05084549143163c93c489f874e0f4a442d1631a1d215672482d51dc50ae676c82b905663b623b2c8550eca1d2c448835310391d963b28884912f3674421488590aa1f0c43ac7fb02ee2072434c6950d2622b242fc17b0fd921563a58853868e21060bd8830905305ec41a482586e21b3e34a85db0d9d1ffe0bc88288a83198c2a044258d3a04d2085c10b110a05ec412416189c2128a09ac14902c1042e09a810b11461a7442087ff02c220940a48424908323cc09a410b82162092212c16d1081042e47f86ab026a042c450853d0a5646444209179113e192442991bf1f721092429c0110046462c966810c884b22944298424826b04d4451887506a6209209ac135114a1f1c47c4135821622848c687ff120221a408983030e0e23c442f8659004614f414d80110a1a209442a8f9d2022227c08388971f7604d2253c4e1094d240643a8901231a261c41249018ffe21d4412835311461c1c0b6929b108123c643a834b1049150627291ac82171d2c085886918ba1504295853d0ca23eaa085c54110be317444f80110a7a008c29588f10ffe042c07682f70e96228c328862b1b8923c62a08c5d0022008c478916b262e2102478c54118ba14f429586510022008c3849297021a3f922a0c8f110ea20944808541130f0d4c4514541804614f414d854125752406412915511ff05dc3ff48f9a2d62102478c8f111e746446ce884091e320943ff870902da0f541cd884090ab0f7407380eb231e227a429c8a5071e21a23efc277036a09ea3a6ccbf0cf23312277cb630bbe2b5a25acd350cf2355a20bc3950e9a082216ecf4109d63ff216dc56924ed09fe25a841711e60e841d283a906d23e6c55b8ae110a6215432d850d0dda405c3f287990cc21f7c56f918d1f6e1c1c47b84bb099a136c28b8113060609fc7f584ef1fda2b6c24382db1556162c3118a63091a17dc13e82dd0d7e43c47fb47df91e6105c1d28f9b06a6260a25ac417074a2b7220dc4e31f6d105e1d283a90836105c3e18aec882f0e941d4841b11e6105c480918d15de0d4c4c6441787420e941d4841b157e19642c7867109061f7c267848d082e23cc1b4812b022601ac25a8ae7090e145c3838ae2883723c41d286eb0dda2ab4478874b231a0e94376841b11f923c63ef88f307420e941b488f911e22af447f87c3157523fe21286571f8623ea478c483099e10243a5918d0e0e) (q (ReplayFast.packedGroup 6 0x1b940e08acf109e280c2eb852307763a3455a829b037e2b020e0c5d5098213e43728493092a17642ef8883146a148c1dd8e8d164e0a6c59d81bf85022f62019c03302d600045e684c3096e09e41e681eb170e050409985dd11e905e63738165896e1452019c03317ba12dc1e78514806717540b584fb09f2130c1b4833b02ca05e41c380330bb6281a019c001179a13dc25f847925f2022c01941798bba28020b5c001179a13ec27c84f7097e130426182512356093c1268479175a2f740b5833b02f2056c5148283146105e60008bcd049a093c5ee8bad02b600045e6849309f613e4126833b092a2f741908bd9053607040df817904e2130c127816b097e13dc128847917ce13048d5828513e629340ef886f06a21b245f181b314961c145f5428582f209c42618001179a093c27d824d02d62eb41288be7098213e48d5845f17c20a0c4fd81df03ba088c5f18b87173610ac413428380022f3412885db17cd05e60008bcd049a2f741e384fb09f2130c127816b175a12fc27b825108f22f9c26091ab02b628d42ed8a3c807f03445cd4037882a2a4a018c4f708b10006157848f0002155c2a8854b17be2f945f18451007e0a145cd400184462e6c0bc82d517b206340008875170e03545f0844f10dd00060e8803105062f7c01b8bad035e2f9c000817905a22f5c26184b70a2a0a8612a83cf0db2407a0bcc223173600c439c876303a2123c24a83cd02f20c4c5da812b247905e61e6817885070a0c019428581a22e1a141c73b0e4207442478045089a2f841418be3007e15745c384090056013c099806e850711443038be4806312dc1419083006e00c45ef8b9b089a144a000c0010507155c2a88bdf17ca1144019c2231735000600087430ec61cfc39b84c10986069c177828517ba0b5c0e8848f092a420c0138033176a0f2c189812b020d000626084c3034e0bbc1428bdd05ae074424782830e261cd400084dd03622f8c28c9083006e00ac5ef803f170d00060e8848f0002013c84192ad170e155c5f1803f17bd0a1614e82a124d22f62141cbdd05ae130426181a705de074427d84f909261254157833b05362f641908283050a001428e48758072124424a808b246521ce4378bc7043e2efa437c22504322f92436c4b70a05036606c871e88db11b4113821f1a0111b6690821d1cd5100e238840308d921ae29285270be5006600c801f017511b625f846d0a0521a604a80ba90cf047417642b9802a006c05d42ab85560ae215dc2bb05620abc1598da690c70cbc8b0462d83d618b242dc0df020d215e6928d1a90a705248474851814a48a23f8c02310a6121c28b85130e02139c428817d0fe1214e01183df07c214e429985f3090e11c2424c4151939211e351925487030dac1c042c181aa0b02422c6ed209d210e03891a490831bc4943483f8e063f72418c5b71f2d134e269924c90531ba481f45f984c217e2412d16f0045171e04c85c6902b460c011480fa4de29ea07ad2eb01e91f3e26887ce90171bb48ce4807829a30e2402c6e91b411dde268877690030df489446cb8d961ffe7df900a8ffb070417747f780723d423fac13100dd18b602b911684cb099431647ef9c22382c3398e0e8323064462787979c16076c6ed4711846208ec73a46ef928e05dc4f042d99dae0b64770467d8cfa38f471d867d8cfa31e40ed8eaa8cfb07640eb8c7e8a7b140c26181648a17149c85544a38316002c00f80951e89106e0cf819d0a4e002c10a43dda546083c0a38166873b00f481342c181a234720bcc12f062504d651d8a370c4a28e2075c5ef25d1008e011816f01d5044e900821281d703ac40e81750045042e25d8fa681d73674011c67d0ce2106c08580110a72008c299839d0946044c40c817910fa0b045318877020e04d480880ea826b128c20d81130fee2064160870702690b06089841b0cfa0e74251817910fa20643fb887b05824a4443b42c18836044c085867d073a128c0bc887d10321fdc1b1885b09b20f748be86230a160f7420d8113231e45f416084a30fee0e7433e801f00320c3c1818873104a218a285c5db219105e640c87f70f8e04d60bc887282270e743dd810b0cfa0e742518113097a052441481350f8e42cc051853d1f36145437386ef02ee201c28587fc8ddf20d4410850b8bb6142a29ec80502ee20c209ac135094621d209ac67d09461c441ce8149105204d437783c50ce21c2c1ee80110a7a008c2958f9d020e1e5c3248dc68f2f1ffc4004135873a1a8c09a46ef8dea1bbc4564113873a3ed40894711861e0bfc3fa4113873a052441484a30cfa19c48f884cd09b6044c7d28f330ff622444338889112a0da498e450b87f240fc3f3878717dd044e33e8671073a47c426d84e3099a052441484a302164684799836902261bd4285886b0fea21bc1878bec8a170da41e287ef05fe1bd40088023003e00645f6880102f22052089c50b100a229c43688570e22226c456848d022617841fc87970fca3622251c39d0cfa19c408c84a3101e139c405480f873a3ce4251c39d083619f4251880f10e51e163c287e508c1128e08c84e7235a19c429e85330f8e463443e866f10f645e48c5887701ce1e3a161cf950586128a41cc2bd057e12a2405c7bb23e11b462f0837b0da11fbe44a898710691f8e7cc869389923ed21cec83d1082) (ReplayFast.packedGroup 6 0x4ee08c813a8f473f0c414473b89ca1c2487547378b1e120c3074357823245ec8c0843f254202fa1a2c34506ae0d044db434593360d1457e47358212216c16343818426171c108814d0a050dae1b583810e6a0dfc1c58a268e6b497450e430d92d20c344d4472d8422201c10947219d023a0c3398e7a8b37166c342471f876a214a389c095017d1a7e26f83f48c5b1bcc4a045d98d3e1a842f590c28baf1944153458582ee23322b8d02f0ba61594155455d8576476c155454ba102002485f41bd837a0bba28ec1771209117e7ce81088753002c81c41b582ee04860b788ce81d30484074835303690dbe0b78a3886bb05bc50842f78b0a0bc20dac0e902420d7435181b506c62bea0dac1b50d4604843e39185141e05b448141b581d20d8c090c1b50e021dc409088b501d21a8c1a688b8836b0d744c982f701d1048637f80e906ba1a7c34b86a306de26444c9899b0e021f1c4a8845f0cd60e8c1d483110242259c0da897b070a3e7432689990c4a3c221d4c35d06de264c38080e90d2e4a641d4899a88bf0dbc1ae89930e02266c0748697131e0c0c94c83a99332189432686f31de90dbe1b787c70d2e0ea4326812b0212117c0b880ed12b9117e0b8895e87534a641b7c0e906ba0bde351834d135d03b618580ed0c523712074c0e90d2e0bdc462835d138a1f1c0b8896085ef1dc434b80e906ba1c044e240e98a0203a417b83a908be0d7434b86a30aa10bde074835d02de1a5c8c28a3a81d315c428e870124a615742a5845f0d2e1bfc94c81090c9a03a418582f7166903a6074816d06de37122b8c55d0a960d7434b816d1475157622f835d0d2e1a8c3e3855186962d022a5c45f0d2e1a8c1a589208a3b05dc369835d0d2e14742a2c7711259147634b86d302ee1dc43e3851982de235a22fc35d0d2e2c2422f87c71431117e34b899d08be1a5c1ae9185161112460b78a1888bf05b4485435d86ba117c34b86a308f32bfc1a2899c88bf1a8c1ae8284886705d44a8435d86b20d721f3c17b12a90d76351869705d70d0490c428586ba0d1c4c84283890e10ec826900e85030ec4059425d84be4a8a0e0c25b254506fe249848f0d7619220d8d1f90d760b3a0bfc17f1819064e5de8c110932302a0bfcc110cee30020bcc18b092612442de85650a8504fe3b1874281b31304261825d04c20bba01fc5b7006f158435d85d28067301424c8bfc805703445c14029898612dc0a0400197ae00ac5c38001177e13ec27c84c3096e00cc2078569176a00a40d091c921d200245cd82bf02ae2f6419e8bdb027e04c445888b903ae078c1a18321179a2f8c45d8bdd22960e7c896402980562e1c0008bbf0066103c5da8029039e07940f98bcd17b62f8c0278573006e2f7c20a87f50e3e15340d882d105aa021c5ec4037809e00045df840f176a00a424786132026102414e82bf0fea03645ec4033805600045df848f097e130425b8be9006600dc0e781e503e62f345ed8be30d12151c33b803f0c2610d4225844d17ca089c5cd403f97c615cc5c3804f00022efc25f84b717be10cc01684150b2e1e8c3d4854d0e4206c403782f705aa2c3c15e8bd8806f00045df804717d22e1c25f84c1096e3d7c0d08bdf17b6157c5f18689086619dc0f1803680672f6c0158b87176a00a40008bbf091e130c25b8131027e00cc0e781e503e62f345f1804f0ae6151c33b83e717be184c204872c806700ac5c3813100022efc27c84f7091e12fc2608f5f17be126447481d703c62f345f1914b14ba09448d58be708f225142ed893a80572f6c0008bbf03e213ec27c84c1096e00ac0d18be922da43640fa85250aca0af45f186890d862f945ec833d0cee1ac45508b5103b20d0c1908bcd16d62f7402b911f073e072a015cbb517b600045df803d03e2123c26084b722da07d47af856917c62f7c5f48689093219dc54f81d9179a469c8a0400197b62f5c1578001179a0624249849100662f9c2c1862d170e00ac0ee803f078a21bc2db85430a8a15642b0819317c62fa439c86770ec604cc18e416b8b6e17d2019c033007f05ac13b403382f200cc0ac85d502d60abc0008bcd09f613e426083cf17ba1b9419d815b175a29745f181df02fe07ac5c392f9011600fa0bfc1590982130c89289ed05a20bac532838914b505e60bc8bea806717540008bcd09ee12fc0bf847914ba2f8c14085d502fe00cc0b584f9098206fc37283cf04ed06fe0008bcd02d612fc27b847914ba2f8c0ef81bf03d609dc5c384fb09f213dc26184b7079e050429e813311b106fe27d84f90982449413c83cf1f0e1b944fd417f806605ac0e0845f170e0774141845f170e077401981c1050a17540b58001179a13e426086e5079e05fc5f1913920b6279c2ef89f282ff117c5c381dd005600cc0b582af02fe152c9568735079a06fa22fc03303820a142ea816b00022f3427c84c1223e3d942be8be303be0a0c372905b079e0f344f742858baa05ac0008bcd09f2130425b8beb0dba0a1488f857d17c61a2c0ef867915450a162ea84f909821b740b58b8703ba0a0e54e85df14c907060008bcd03da2f8c0e082818c022faa0e0c001179a07b45f181cf055e07ac5c3802b255a1cd42a580330baa05ac0bf84fb09f213dc26084c3096e05041e68133037e0f3c372853d11b106fe2b885d509f2124c24a84c109de))) (q (q (ReplayFast.packedGroup 6 0xcfa085c6fb021506fe2b081be9383043c4e040ff89c203fa531c2571f8d29266f88294901f4a9c4074553a482410a079c55301e523ee37988fa9417019c6c5463b8b22225a17bcca10869050e0a484db091e0a2409283ad25d6050c352863a8287050c33682f68ecb404c452470f877a1762332d275141602a45244647966e0a021f9c64707e1040e08183f28c67176c65945e58bc21d922ecc5d90bc9050e7a381430a8517ae3818f9c81ff03fc1f945418cca107e2f5907c81f7046488e8f21182a123c27286630a822c8c7c190011eaa03ec05a841f0c664b4c38782ec94bb04642a08b231f11296e2008f52850305241d88d230501294e7a392be94a3012c2184a4f88e6008a16cc2d91c8d292e18b85d286eb1bc43738771129102d608c908b016a0dd4012425984b207e21bac91d06e9291e24085db231221ea51bc4872039287e2ed88e69433412c7f44a15876e3e12504c6971a061b0435f85cf23ee4af24fdc0fd25dd277e243900e875f04941d749a7877a03ac85b802311e103ae1de80eb017213240b4495d9f320ed42648fd2867f0ed40a4833e9287110c2814941802a045c83d42cb820e0b2a483c531120d17ae2f780230bd5247627d8162920f14dc2fa40b5a11602d401248a1896e3f3a444c47f16b9221e2ef87658152402a334c10f0cd21a360bd8b648cd305ec346810f0cd22da437684e7120e1a34273810f0cd22da4376816f146e4bcc2898b3d0eca2ca47f887e70f6a1bb47cd848716aa22845ae47659112221c7c446698cd23fbc34646698d1a043c910868d021e139c3b28669120f2b447cd851316aa11ec243858f09fa2d72334c10f0d1a05bc51b8889110e0ef42c345c182921bec1da8fbd1e7a12ec260866921d6170246ac6fb0a2d202e05c8f3e8f8b120c3c287e109b11d963b286f90dee2dfa3b2cb650de62d9a26cc4d900d63f42346c17b021e05dc49444fd87f21c6a1b3c3bb024a19ac245906725ee05a427d850106ce1a3428784ca89e713f427f8338821f043c3738771021e1f0c279876502ee202a279c7c509e62a0c53d480b93ba276c37689df150629923ffc27f233d1d9608787c30eca1f1c379890713b51f164a086ed12891e8e2f080a90ffd1d9637986eb1701043e08791bf1f3628543d184e7231a4644289876514a628fc5288483090e163c28686570d2227ec52347a3942a043c3d1930f14c625723d1ca151f36043c8df876512861f144d38b33118227744ef89cb258e24743d147659f361f0c8df8b7f1702293c5b986910f763e943b28b31097a028c32d8513090e2a4c5bd47c5942a3e6c08791bf12861f147d28765097a028c289848710162974599869111aa05dc49948d5952605dc49d47c596663e6c46a8a53147e294450f92c70f8a1e647b78785105248c45234943942a3e6c08791bf0f76294c51f8a511286163c64f92c90a26282450c847b21461edc4144a15942a46345254a159f361f0c08791bf1496139c289848702de27744ed89df1396274c48e86910cae029c365491d8baa176c8ca89d2821f043c48e84e70ee246348c285130e122d347cd8b4f08f6121c5a58b450a1a1a4432b8b490b1e27ea48ec10f123a05dc4da494394b62852405c1771285043e08784e70ee2461428987091f3611ec243834f1015043e1a7810e920f241c4a04a6382ee2352087c8c10f863e6c531810f13be1f1c5324a6394c62302549c5db0d95298e1a889dd0e0e4a6c53148a18bb62282405c9df13b6272c4e9850d0cae163c3c283f918d6202a53dc8c102de2352087c9db134e272c2c7810e838f120c0e34a659182298e0b8895c94bb05dc4a24a5b92ba0d8c5284a4d8e120f62525c17102de2302514d0b7015a05a250cc5dd141128462af85690d11131621d85ef098a41f2507c65f0dc918b605c802289e718b44a144f189e613c244bc8971541281e5038225044e3392503cd530446387a500c1d518b527ee3c285db07f23ba2278c4f120c91fa683284f10fd127e64fc8b7d0bbe2bba4fcc5dd224d04ee273813a93eb062c0c68399066911e614289f485d70d641754285850a11e24facafb16120d4c4c949f39cce08646fd49eda15e103436249e98432318a4f3c4b9097616224ccced51d61261e34e833c92ab346c10e8e6488e30f7c1f08471004524864908dff043e3792490c2251d3d240e68b82271d591cce14787329203023c3978621a53a1b0230ec69d052218e430e862091ff023c95a48f9891e140a11bc001181208dc5d848f3802a002408648f1815a3d12474c4e11199235e46b812d025e319a46bcc43026636c2466d0131199233e4678db11d020ab473848cf919e36d41518e72919f0ad41528dae919b43347ca48ad8036003405048ab8016435a454c5692129229e01e819c91471494819410b8216145244ec13d022e468a44dc06b13e10996335812505de4bdc13281689133040409c48978b1e2a52448c89113f522561d1927c912327e43c789f4910723b43c788e88eef3c143bb487d9f3a04323a3c5310e8d21ee3d7860c90f30cd47cf833a90ef1bac3768aa090eb474c4fd485382de25da427c84f10a62322427c171109d21be46f817113d5214e0b881771299213e0b788b089bf137c7ca47b981521ee2413c5130a2e1394385480792ce05bc4f447f589ce41b23d4d0db0271) (ReplayFast.packedGroup 6 0x37645398593161d3a7e2db85f09ce7196447d4e7181fa04e4724c03d00760b3a71ec63d1c1d38461cc83d09b8f03f46e346cd80da1b326f8cdf10271383e0c68fe29bff0e944784df1827a13ac040800d007a468a48ec5fb1d810716892891d038937960a9815519a937560c6852d030e14fc32482c690ab17741c688551db51fae3f588789ba705ec88a4c79876a31e26e6c17b06ca0d3c5a04d619a6e19dc6b04dc7832a0b3a666c2ef21f132fe0a98ccc98f31f8c65f8e8c96d31bac63c4a4f811a293a55fc43f157d1f660218b68855b0dec3ec40f3855a03ca6e2c17b24852e1e0f58b869b7712944744357a5e60d5a44ec7551139100e2018474928312544a044fd890613f226cc48309b10bee0bd82fa815b02e401180ac96df04a48ec9292955b0e345564b619eb6471c108820f227e025c22c8527001623e41fa460b8f5e182a51ed22b134d1d4e120875308c9279656b850288d30464234496392c605ec51e465f96de05ec4f24637936e1eec4af45419b763ae424c8ece883f197c20f86370a810cfe0c6818b067e21c2541c6591505125e095849716c1127e292849e861b2fbc4e142fb861a0bec17f89749b6b05dc4924daf82da25820dac17b0369369e348869513712dde3758b7696c3042432680ec86eb0dd44954a5782ee252252ac6f313c9219e3318866947727840bd8b6a93af275c0bd8b6092c328ec0bd89609293369c4a386eb1291200652b8a548937105424d47c18f82200252bc6eb14ad369e37986ed1295118637684609b431bcc2d04d9da0ba40da6c8c0591ea51f4e26d87d300fe015402c8f549b1f162c3ea4d8b9f36020a6c4cf9b13292ace5598a3c992f05ec64b4959946605ec4ac47b7a0d61eba3acc0e70eb11e6e3db879a9a6b09440b54d2582e22542572cae512bd343e68789e08a3314640bb8ae28a3314644624d2393c205bc52a46278c4e35f261bd2d7186d1fa629390c689df1fa42774c7b9a32034463d4a1d8b9a409a400c80122322cba400c8011439346e90f89be9a1f267407688c49a0712044df4cbf8b8642ea659c177123123c685b88f0943b446c50e4bef82f62fba650c4e720ed327e2ed88be993b05ec0ba895a992f05d44b14c7d890601ac044827718f912c62ed84b10f5e443263cc5db09024432635c52f0a621aa25b8cf9b16e13176924921e98b705f446242c1858231f40698c20929f0df44a74c3997d2270a60ac9c502de28ea607c177125d3016496817713892fbe0ba895e97db05ec5f5c17d11852fa60bb892a97cf01a4036893497cb49ac4754be394f62a5a0e4c5bd048a07245ec85d297c304fc1894bd7803a2f5a5efc5b71ef910d62c08434949f22b40a746e187be0f84527423f8b7a062c7e086e1250608fa5ecc5bd17b2471a5eec013214d2f6e1cb839f04212f6634e838097af00840a746358c6a3eb25e6caab1e692d962b092b8839314942938b6503912efe004914e976b023c7ae446b84ae11ac2a547cb80aa1f2a5d8c06d16b12eb683086c08d0b157c3424b9ba3ca07fa5c3c039237916fe2df85f297034bd47b94295a1f20a525bfc0cb019e02225bec6dd25064a32506c85114192b9e57389c496f73e743274b738d5247448ee861f059242525b4d13d033a068431f8684890b12142d24423884641725b2c01304252aee55d82028c3318641978ad6969f2bf44a74b4d946e12e48754b4b8086012c22c470d812a016e05e805b0e192d2625c84bb0b12425a5a2c4e50d15016e02d80bc8e3301ac54a41c1838244445a281490e312d1612d92229063062c7a3929c884316dc2ac857703ee09ec418842104ea46e423985f0966b014c0404b338aca45b2598c8b100d625ba26ec2d709b92ca62358f4c9647493c4e34aeb95d646644dd837713412bae4d789c70706268a4c2caeb0bb617744c248c9924a01b4471489b9136234403688c8913701a444d4a03940602948914a03946a02a45014afd814a029c4c24aef92be163c4ac4aed8bb62752575c98d0bbe2762574c39f07a90e2692389af0712271a573c9c30c4a2702572c17111851e863d0895702fa22ba571c96102e22312570c12505ce4bac3d5805d02d12b7e90f802295bb45f42258f2095b7462c8fa8fc495b314a429b85d295af17143544ad189464762567c7bb16552b2e26d921e959305ec0b78a1c958f2cf459f8625168104860bd8120958b3cec361929d12412b0e082928b23952afe21e8f5b256a13ca55ec0392062028255dc03920d12ae6453819d008e04e23fec66d0ff92ad62418b00956728e451a8111146528960358069150d1fa62ee85db159d1e165128b3a89af11f426b865b0bb60fe43f4450d9f362c02278d21f1675044632b85db02220fe427841118cae14342c7878507f20442541c2f9150506f633681bc8d03196417f8680955b195c8528fc31fd90a2e07c828b20352aae00e90e2953b002c54e4a9f90d60a0a401c3771005118623e858f08c118b6942862d0b0d2a7621f90728b43120454e43ef8b42122c84983ee953b163c27e45f59b22363c45191cd0be92a0e28380ef1fa911862ed860f0f5e1e047b784608fb321042ee87d894f701ac03688ee945301ac03688e08e37047402f83bb14510bae240871a81e700d407940fb8f7603ea142c2eb050909961dd826494cb134498c433f8d46)) (q (ReplayFast.packedGroup 6 0x164c4e641059d8e089c68f40db86ca3ae2042c2bb053a0aac796808515b20aec0828009053a01248be868701b612f433f82f50a2611ec3738fef0e96487c245835f06aa270c4de89bf0222271a343c11902110bd604282bb053a0aac79682f51f5a2b6217ac2bb053a0aac79680850e0e2b620c8c32907a1021615d810500820a7404282ab110a0cc4973829d010a3cec15d810500920aac796853100120104343803b0a52221494985c7097a144c1af85a709161f0c13885a905ea281c0c886e08b4f0d841aa89c485eb4a4c14e827b0f86169c85c8a0706be0bd4370d0ff12e91a1e44281cd048a4a4a082c29d05760aac06f868702091a96112822719bd1a1e343917d0d49029605289208d4b004414e801705760aac06f811b11560092343c011053a005c15d82ab01be046c01280851e5a1a9434386e10022130c2818faf01322212370c2bb053a0aac0428f2d0d4a1a1c26187148d0f004400b832b0ece046c561466b83ba31ba328cbf117f22eda254d157219e12a20aed0bb0a7a0574799464b8b0634d229fc1e5227514ce1e785328a7737cc1118d108a6714cc29cc219043a33aa153c2a719d6089c71442a7844a0a9a299c3cf0683344c1118df4854f088c6af42a5825a333a151c12f026630620c4c189056a0a8c76e41899b9e36fc1528dc2817705ec415401d8cd606240c683bb024a0bc200bc0171d920a9c0bd801d01761bec29940bb802e02ec76442a7803a005c42e80bb002e206c42e86fb0a7103d640d81770ff1007600b801d10ba062c0c6881b01ea20ec1b1834b111e21c40a4898681773e7405d40f5802e00740b7881a803b03d400e8809002e3b240bd80bb091e136c7908f9d0dce0a9c90f8822854f05ec0c58187148e172c44283590682110c4179181102d02ee0c38021001e063408680bb054d03d600b80f4803b005c00e80f5912605ec419401d8022062c0c68369066a005c29f853b0042003c00e852d0c9621c41c180f510c9192e0c5818d06d20cd40bd8371102d175e43685128a730d8c447453386b220ba27ac18b030e04a205dc53f0a5a19443a5864e802f14fc0c38021001e14b40c68017017613d47ce887d0bad13d605d80170a7e061c296818d0e12192c15540bb89ea005c0c3818d01760f3c155853f0a5a1d2c5bd40bb8316061c09480bb124113d60c5818d066a005c27a835f102d13d61a480168177113c97840a5879e3b3200bc017109a27d42998858802f005c2998859073613d200bc22b003a005c41b80bb014a14e429d818b030e14b443085d30b9a35da29cc83702e246343f94533869e2042295c97b02f62aa2238d0d5033a010c236442f8d3a4a32212c2231bdd0f8657a8af715f2044457943df86ca0d3c3838afe84c743e47ef90e7034105ce00886c516ca13943434023801204648c8922b01fa37c200fc9a9136e3fc44f140118a56004429c85d31029006633b8ece8023008c2438adf084a006442f86e108e2098c12b8011107a2b7c21280190dc211c412b802307c20f7c509801f02f605cc41a401f90be2b7c238842500321b84131825700221cec446842f22cd0046008801f0e0e0284768442f95be109400c86e108e2095c39d85330a56463421785a524b222021bec4831d7905ce39d817b06fa05cc75987ed090610bc4104425884a008c3838aae884b008c2128adf0fba1fc40bb921d0ff51fc6011873b106a20b440e8819104205f41b881c70fda1fc427381190172465c8f845ef8bde042a56fc023090e235242fc6e7155e008a39dc73b15be3c243fdc85f0ff53c260bb873b02fa207239dc73b00453b468dd8d2695bf13b456f4e6f9cde087c7684f05889e144277ac4ff09161152778c43d062e114a508c63f14220b3a775ce4903fd3ba6272921e9dc7046488e46478416191a766cecd1c52087c6fa4ecd84320894750480982f605d44044b3f967e05ec4db4ec990ba05ec4084c9b92de25c44ba846112f1212e0ba8958901b212c0bd880c92cb0d7c1a48355135d2476530817b12c917fe48e8ebd1d8e17fc764491d923a181c3018ecc923b247475f4a0b9416326c7ab8c509ccb087c6b24d699cca32dc1138d689ccb08941118cc69b5b08746d684991cc9336666c8d0503be343276dc2271da13b6612482749cc708747314ed791ae087c8134ed58c4a18ac4cd4ec1a52644fc4904eb986c20d444c84dbda5263d4449042c39ebe0b0a4bec55f19290dfe4be837f13410bd617a898f061226a217ac2f50602266a50cc59314321b3a6d1d0f723450abe46e806b14d90a7e6de82af05620a7c6d14b4f969e2bf4054895a961f2c3c4614a5594aa26da755c97b20a22642721cfad21f132262c98b7492a3390c77581db19110216155808505752016312880487ff263c1c7895080eb01d41ff4dd980e24522657c99f133625ec0e38994955b0b3c06f82c6895f11ec83141a9860206a47b4838d155a12bc3f24b1b8d461d9c19d4b1789724892491c171124528860b88a2096273e6c2d5458582de161252ac6ed137526b64d689e10dd6278a4d6c6ed14a925f61bf897d070e26b2357c6af195d0dfe589837f071a26ea589c97f07062632587c6ed118d20060b78800956314a414b4825962e2c6c55885a116251ba632b86910dd2189417490a89003200437986ed14b1006600c882494e7) (ReplayFast.packedGroup 6 0x42ba38dd1c71d81074e3f981d103a511c623881288d9f1a7497290248ccf036c4ce4653a2be2404949452b812a3e02219c4e521d50db64bd836d069e2a9a1b6c36d02de27f21b6c1490a5609fc3dd90b10fd6128c43c41a782f6069c21942438cb6200a0d3cafb02f6090c4bd81a7131e139c1b6899f1fde267437b8653243e265a329cf9b0dfe26542d0899a86db05ec4bd86f11ed21f9c3c3921f132e221c6c4424382f6090c90e8996848705ec121899f06da1d2c4cd84611b110db697982848487005c31641a782f61c6c09283c50f7605a44c880a3034e02e44cb84810486267c37883710d9e176c3f387870ca63622121c7bb200e0a120d3c17b034e267c02f8afa834f0f143dd899102f625ec1b681250e3605a405190b70de23aac2ee87e70ea2090c0d386668e3705ec6c4817b0776267c1e283ad13220edc4bd836908121bc438d899702f63ba4657471b82f6267c34a87a322111ba6033885e82e71c0c0b946cd8a0a1ba2008c18b0021157614e855c8c3f11f436642f3860e0bca26ec1d909b9169e1af85a685870b0c46641a98dda06a200ec01d0e350cce30f83329be3383c00b4ddba0fe005a446c18d0c3614e2258c6eb0961070604a81c082231bb408843ef89c60fba3dcce0f22b50e861d0888c86f70dec3dc4dd5905a1b026e7cb5300d6249a626cb5302f627224f4c9e918993556000821f17ed33666aa8f5a96af05ec1b2835f161127365ab817b139930d621d8cd8941b1354843485190a22832444c88916a9274e10f8c3490a321448a249cb93a611fc4e548cb9e86483c4654dcd80ca00926e1c2bd23c136fe7978f5c8a430aec155810901be432a22dc52121ca435422d4db19baa005a6d6ce471dde0a1c7734c8d991a087c6334a259b62437c74048c9944a232256bcad71bd2089473e4ad78432087c706433386662b5a65acbc1044a2fda357cdad0d5e32d26d6c6ad0d6232c26cec9bd06c62d624c6c16f1385253e25c921e86f305ec1bc894f13190de61e2837906f6258a6c8c17b244d355614484f28f431e8475f41db9bbe35540e881db03c6376a6aac1d11bbe313c0ec8c489a6b32041128c4c8f4308946fd41b5836a1e824d4c76706790bce0bd82f313512fd65fa850292cb25944c8834f0686264a68ac28905890c160bd8307060a230a675c409025610ec2438c7d19b333646ce807e99b3014c6c84cd79d5e39841188e3a890b15dc24285f0999f20ac83e47b789021edc5b445c98b9214e2644d01308b10abe50582ae95f705ec0be88b4932326440bd8afa979b37345e64c778aca1da2076c9d313aa22fc076899697f326542c9896697cb162429c4bcd979a26bc1a889c4979b0d6c1a189b89143228490f4bb7a5c209ba5c0c3971f1d2dee27d8501011a0c9c7ec813896930ddc85a484d977e02843b3808f0675008e426802311f511a64fd83bf08d118b61de862c93f704644fd813d1bb203e40568fa300492cde32e86889637000410c8bc0958b2b14047892095f319fc2278de6928f247c1a88946813b088c18b8bc1013a4a4c09483d90d6e2f6470892e095ef345410e8e5e95eb2384036891a95e731dc10e8c328c4347643104ae19a3e08747344ac39586308256fd0110b552b0e10e8c62955f2f9c5f249f593ea3b1a554caa9084d215e2a0822710ad2aa66d6885694a7006410f89519cda398433b8e6890bf25440eb81e31c9d10762078569226e04e218bc1870e0e3edc3e192f1260a0f541ec84b7097212ec25e841d04ea0e941cc8255049a162418b86c50d821a6c42f4317a60a061c2b281a1105a002c00686bf029e0c5c42f4a1385ce3d8c15e875494133c0c10f8e8893eb087c7344647872e3e3c9658f708527038c19891a3052500460088646816f004405b40af802202ba47dc0111bfd11a6008846891e3004447848eb80222f3211fc011047d225e0088b80912700445a44831802220c2446c01115c122060088a528e1f0044387471b80221c6a1f7c01107dd050e0088142816b004405a428180220a0243ec0111f1121860088a088cbb004432e459b8022166a3d4c0110f5102ce00880b28bb300442ec45878022161a42fc011242121760088b36908f0044423485980224b0a426c011220d154e008855280e70044039483d8022411a407c011101d1f2600887c8906f0044829476780221d9a41ac0111e8920ce008908c905b00447fb47ab80221eaa415c0111f81208e0088f46904300447a4454380223cd229cc0110a8500960088024868314e41a042e98d22195c31282e911f520760aa8d5490333924599873523f1205640288969023464c49a859311d518de31b89a88dd30c44374480992ce0d844bb48058b2232223fdc5051009006676380191d5914b629692348ff3312c6eb81d71bd11fc60e887f100821fcc0e9c2271c1a37840eb8c5483a308940e98c8d03a231820e9c1dd03a6391a3f8c0110ff61fc40eb8e0d0d4a087c3fc8de88fe300446f08227043e1fc43fc8dd68ff7004462a8227043e1fc462587f9831646ca3f9c7f1044a30b40ee8d308fe3306c66b81d719bd19ae10c866a8fdb1fb470f82191d2d1fb6112821f1bdd1cee0ec8cd683ab077c0ea8cee8393073c6728d2f174a08640e88cd9039233da370cf151ca20764776468780222c6a33fcdfd044a3b1a17ac1cf21fe))))) (q (q (q (ReplayFast.packedGroup 6 0x48c1e78271030e284c146819b0b9323c4427419b830e09c40cd884f220a3e1c09282571db213fc28087fd0b910e7618b8187100629f415e85cd034621bc46f839d11f5068e01188dc8313061c1738a7d0b9a068c0c4804711e223764f5816f12d106260c482c914cd068e0d18569083a45b462388de914f2ae445388dd143a29d24a2ce19044a3c5246cc4c3097e12546e644719dda089470441db91b2092412582710e0e1c0438481db08e2143c7cd921f04e21c1c3808709127b11dc49dc365193511de54a8a9b15421184552447188ee3e6c2d58471044a173440a8e1888e316ac4698f1483b7048c13888d90e122c4c0ed824b08e21fdc50344718b16076c49d87f708e124ee0ec81df1bc217ec6f148d9922e1c0428787090e0e09c47cd921f0b5623620e5cd77044a072a3fccad703a2244c3fc81d7043e378248bc917043e08946f649179d2a086470d49139896087c62a41cb9cca35da091c12304a2091413887070e021c247cd91950b56072c46cc8d30fd916d665280cb1b25072e13881230e0e1c0438488d91f36015c7af88a504a2465412281cb0b56234c41441cb84e214fc2da8bbf0a4a072a02bc13900ae2ae420e8525057a3f7a488cd51043a3a5246cc24504e23e6c5c391bd007a2212335c0a1011a3cbc180c6b71495093e2b280470341048e0918f9b049e463491b424f84e2015e2738057005241bc65092b08247093c128824504e20f3c38087070e1248dc8998f9b232a015c46983110246236433582c306022f9c6378c53043a43bc61542c389b63c84161844f0849236646c89f6824744140b481230395236643a88d911cf239c23088e491b304cc0b8914d194d234e40a836505ea326a414c8291a1a089c74b4829843e08746a945b584e20c5c7af82452392010c89d90e50a4e14a432386a9115a0284087923d1e5e000410f8192862339ec10e82191a5e43bc70543018ce20c4418085b5220a1c1c7cd919515b2471441488d911a2118446948299b2e20a46ca894b0c4a2512414c93d0c4a24ea2dac5b5122e41c448984611f362442212c425043a20a24c7cde9044634124bdc21d1a65259e74e82191c49242e6ad82231c49070604a85c702ba07045cd48cd974e088c5e3481d891e083a286c50d227e207243cccbb043232da414c21919c920763f686791d99200640089ac8f8b25240bb89ac8e73171c431820e8d4b30b40eb8cf88ce703240688c3e896b12d46ab8d2f0cea356225acd610ce612d220dc41b044e08748d745958b2a31fa305c86d0a21179e76885e7043a2b8433c8e608bcf345c33c8d1e8a1b0a9c503867908e31a9469882231c19106e20d8d05043e34c220dc41b043e354c33c8d5e8837343433c8d12849b341410c8cde841f171c9468f7b041d030e04e827115b2433c56e8f9b0b96030c1b2899b0de609348e391bf021e26544cf850505d10936379809d04e20db47cd853324fa2f7c8ca824d0bba2092126c09d04e21bcc299927d104a20a43f387b516d2179c88640c3813a09c41b68ad9219e2b747cd85cb01862c64588858f090609346718487162a221c2ef87810c1509367cd85bd1f02471c2e98a9d237e21ac243899d13f22072061c24d018607b67cd845a81870274126841b04e20db40f681f303ee073c44285c71f36421423885cd08b2277c0618b150a5e02a47a78d6888e311c411180d118a911c61e28c2d19ce34c467c8d5d026648bc39c876306260c7416b86751a7e0f3c153445ba46e47ea126c7c30835045e0d38992813b045c126809c8837069c238409d962602720a0c74b08b616aa04ec117013a05043e2845b0105050608b809d114e106c503827b013a229c442811702821c2443c441b822e02744538ad91f36093453990cf15ba09ec087841b0fe1015e04180571436462c0e5441b95b2433c0e4822302aa388476a899c849b1f0c13d4117813a229c09492930b7a069c0ee8de7022e29340a04117822e29aa0eecf970e962c4a08bc5930a1902761268117013a077494985bd1f2e40bc7cd8de714e61394526868920de069c28e8bf883bb1d9484f901321d2491442b81a7021e2c1204ec24d013a43548748f3b0835027608b81a703ba336c0aa809d132507761118c211a2e07740998a6b231a237208bc117049a09d412392d904f5045e08b824d119a05dc33382751db2091c85d8d24919b242c1b288b490f30f54403c24704e91fc653a836512cd045e3e281a7022e11c65ab8992822f093413a824707aa1c2408b81419f3629ca08bc24d04ea091427381410236045c55c87f5027211c43f8880688e309d412383d50e1249f4122813901ce1f1455c84e70b7a48dc0d9902f1bbe144c2258f9514e10936238824d194204e455c88850f8a2b6491b8f9b1e5a1dc413d8cdd0e1206cc1e78a7321da0cd443c8a688f8b463413d445b89c63edc13d4425884a3432126c4711f3609ec3e185ab14e6093486a92451dae4c4c45a424d9f3611c422d827b0f8629cc2d58275090e0934380887914da27dc46e8a6f0f8a29da43cc8850392088c10e8dee849b0f541d2824d1bbe201a22dc47104f64bc413a8f9b08b6158c67184810bcf120c586456393be465421d85e70ac5217e2de92b4900706740cf800d15611fce3f9821f043238523f9cdeb044a3a2a3f5c039008204e23d1cf810016) (q (ReplayFast.packedGroup 6 0x352a037c13301ee07940e7805b079e01bc6838d1119da08ec3ce82870e8634243b1844b01aa068a037c13301ee07940e783cf036603dc0f281cf079e1c1c03741b3878a33ec6a0804f09ba0b5c1168743050e1d8c6a48313053a404a037c71d0b5e2b6409981b319e20c8c11a806f19e6112c3018cf480df1054940802d0ee61de47b687230412000c03741b382660f14118879d050e1d0c3b180d50346112c69c82d706260c6c14e82b1056619c48f090cf19a5068e1e28d451a76404c16b829d0625066e116828683130fd416e810682d3037408341679dc204cc64940f780aa09d202dc0550b8e061c1e787071f36427c13a8bb501722d2c22c81f113be065c1fa881d1132016c02a85190b9a0d940608b4f0ce6331a05cc5c70f46322202dcf330946217202ac05508f60f3c02d80b901ee1c1c091c48109062dc205cc0b90f2a05a427f902a81ef016c1e787090d56015423d8f211b62161c8cd80b91f36120c24089c902ee24c202dc05508f609c437387070e021c24790805b0906048c07b8f9b0a261334273816702e224d449c89331022189428291b482cf28fc52288d10d9a290207bc05509061c1c23d80f68247173407bcf9b1486144c0b884e7126d016e13880550902120c7cd8a9113e2487c0b884e711c901662d68171102101560c4805b00b201540918271079e1c1c38087090a1e021c7cd921f0106112c07b909f00fa213c4698dde81ef020c90f80f711a631bc10e8c2a81ef059c5f38591084a0c44161824f0612075c09992d51c9a36ac72b931301ed062602c82710312362c044418984e2015402d805902461c1c3808709010e3e6c374856302cf2cc41b2847680fb092485d8ad080b73e6c138812300aa0164877844f177e402402d8041011201f45058b310e123c840d8870706be1fc203ec2710b563e44382923680b70154224844f2102317402a908102460f3c7a8826f007e0284227805904e22efc804808921de059c1d482bb1f363e4c157405980aa048c13883cf00b2016c3f58f5101424204227826f087e114401f930100fa059c455813905521084275842d098e04f20b3c03f15560b3c0b384c30982124c27c884d1999059e2db866b064e149436985f080fb10fc79f847305522c5a02dc27100aa0164091807d049609242de81670e0e1c0438484e703ba3e6c2e9902f254a0fc449e85bd205e48dc56c8ddf03920aa402d8223042a44845e288f30f960eac33741679f3609c4383870909ce205490f816706ca0bd20b3c7070e1209c440a8701127501f602a83cf00fa1c1c296858680fb09c402a805900fa109413880878e0e1c2491b81b280fb09c402a8059024601f438387010e12139c4fb921f1f36163c31d85ad152e12c4548407d80fa088c10e898f03b2375a03ec24d03aa1cea02dc2cf0576027202ccb33049e04e202ac12304e20f3c0ed81871ebe062402a841d1426008c73881a10a4a149c294805900b601540ed808703120164138841d1ce206842af81870046048c1e78a13062e092c124807d02ce089c0cd81d90bf633ea0cdc5fb1a65059e1138d2f19ee34f46ab8cc505ae1ac40ad8a2280fb01f40b38f031dde39546c9815505ae056c4a9416782ce07640648d8482cf03246b7407d9aa634c40ec8cf880b7048c1e787010e12139c337851308b2121c27b843f0be2016c137405983b609c40c48055083a39c40d085270a4a3d7c09183cf176a0284840805880ab021c13881db062e3d7c0c380550b9a01f428c816711f63b64023803d04e23b5c462809f0e123e6c10f88050b5634320b3c3cf0a323f340b3407d84e23d7c09183cf008644ec5da80a121021494293805984de10fc3808ff90be10156138812303b6021c18b805500b2010c8ac90810dc216d438087090a1e3e6c90f88d280ab09c4957805480b3016410e80d10ce63b6463840598d4a34c202ac1db010e06241388f5f02460f3c01e913703ea020c03e805500a6016429285270a5215a437084290e021c244528489021e43d42f8819304de132c10a86470cdd0626138924521ca43a455c83171ebe1c24452809d06be043c1b08d0e810f09c40ed8317010e4914453835f1011021e13883171ebe061c09183cf03121c0438488a513ee068c42788fb001600f4021808705ce0b2435391cd042a3b5c87988ef05a2237a043c18704e2062442788fb008600f400583cf216e3d7c452810f062e021c380870913ee068c15f819b051a0a6414d8537042a3b5c87988ef05a30e0c4704299a01a4c2c12b8ed9144a3b5c4bd8a1f11dd068e0c380e7008e23c443a889102e2220a0c4c70904e227dc20e8e71030e048c1e78a1303463d7c2538023010e0c5c38084e703120af41ce418985920b6407385cd10a62242043c271010e0a6455c4087810e0624138831702461c0438489f705a23d7c18188ed11de22942e689150ff60b5c1698e408533021c13883171ebe061c1e786e7083a008c25382c901ce043c380870913ee224414c88530b9a1e4214ccf5f066a13cc5da8458810f062416882711006021c15e82991ce2139c1cecf9b0c610a661388187079e0a6402185c8853306241688271010e0c5c7af8709114a27dc48a830311da22c42e68625013e35720c4c271062e048c1e78189051b09c41ce819b157206740cf800d0a520a643dd884e8337) (ReplayFast.packedGroup 6 0xfe1e78055000a016c38387091f36017422d8275238e10940308add09b63c8401f902f239e487c2258103231e16c41d082e70182034c0f5823301a2032c43c406180ba016c383852d0e02015413a806317be06ec8ca8061018202fc00587aa80c3015413a805d00c606ec02d8707246e3e6c3808bdf232a101c56c80050e124b542ae845b238e10941e7910501a60184287806f80de338a069c1c90b1e2b940bb88fc80c344148e380c3058e0b3c17182e501ce132c030823680c7016c3838ad9000a1c2496a855d00aa3e6c22d827503fe20641ef866680c3018403183851245018e52c8351146101861c38391145a28ac3c78a2e80bb016c383923715b21c24380866f1f36116c296805504ea00141e786e700ba07fc3e98bdd25aa3e0440c852100c201fc0068297066a0f7c1bf8cae80c3002400a8053052e20d419a80db2159017691b8ad90cde14b45ef81cd00c601848ca8009002a01747aa8107106a4b5416782bb104a16141ff8cae819f47b40ff406f819e034c43c405b80b6143c3808707000a01bc02a83cf01ee0f3c02a8005110a04fc3838f9b0a321734078413f8b8e0f742518c8702b903c63848005110a015413a83cf119a083c0788f4f0b8a1fa40e040f180aa001402d8885119a083c037890b079e1c1c380850f01ee42ec28c89df01e103de442818b04ea161c6ec886913be35a442885cd121603c61b2898480df015438089df0bed014602881be80b7001402a88850b8e115a002c05b01ee07c400280f1191a0f3c02d80f7000a01bc0f881e501e204fc2b981cf078a05646388c69044e0b5c60f815b02ce06b43a1876306260c5476b8677081e31d20b3c05b01ee07c41e7800501e2079409f815918e231a41138c1f008608e484089d282b70a7415988a918e9056603781f103ca073c09f8573078a087c10e8c93185a0b5c1168323008606b43a1876d0726056c8408c3e827f318410f8c5681e30f3c02d80f7000a01bc0f281f103e6073c09f821f043a05640788cf90086032c8408d6e81e3087410f804f0346059c11680f1050e0a741598d4711523c420b3c16703363be20d1d013053a03c406a90f3089a3bf2078c3c501e1056610e821f1c8e3b84698822d1b5a113406a8eec827f001402d83cf01ee01bc0f2813f1cfa38bc1138d0502b2181c73c41599cea113473b82870e2208e473f846b1ae504fe002805b079e03dc03781cf02660564027813f21e63a2c3038e87089a3a140cdc415250200b497f4159800a016c1e780f700de079471a822719da03540658e311ada17ec2358e36827f0f142b9804f05ae08f40df873f053a0ac4159877520264a046d9840f1d1d01be0f281f103e6073c1e28a09005e01bc7198e7b1052010c09f8035047242046ba413f853a0acc4548e9880df0f1410f88291dde39541168035053a0acc4548f1c805f329410f8c6e800b03dc0f881f300b61594002802f18de2e4410e81b3185500be06880050aca03dc0f9805b005e00040d98d0c805f00bc00280f703e6073c1e783c500de47848608cd11a5e34f415880f1845a00d2037c0050aca03dc0f983cf032a01bc69e8c070cd501be07b8195053a00bc002856503e6073c1e2822d006a34bc5ff866a806b013c09982d7062604fc0d5402f800a159407b81e503e6016c7198bd3043a06cc67b40058aca03dc0f281f100b601bc0028b8518ae08740d98c1c800b066c037856501ee07c40e7805b079e00d40008c69000a06cc60f400585ae0f140aa8159053a001420782bd18ea319433b83210e921ca2002c2d711ae310c0df8313005e00140784159a3c204e446b8c43056222d201ac21d033601bc07b81f1039e0f3c01a8573078a404c228829d184a0b5c11681ad0e861d8c1898315054619dc0ea4035833601bc2b280f703e2073c0c78055079e00d40ac8c510822309c5c681b282b315cc1e2844f184a0b5c191822d035a1d0c3b1876d072605640ad8c17236e42bc14e858f062900d62b9819b00de03dc0f881cf079e068c2278c2505ae08b40d6873f0e8a1dd43b78c270a920f942cb80350cee30640eac40f1861068e0cd806f0aca03dc0f281f103e601541e78431034630945c581b2839323dc0b88a0483470b5c1168ab71ec6144a0cdc06f0aca03dc0f8805b18ce2e2410e81b3184501be06881a300de0f3c0cd806f0aca016c0008d050367010c335419b833634a411682871a56112c06a8d2c8337113c22880d51dca066c76f41a380de159407b81e500b643847178bd1032a08743358cee80df068c068806e834704cc07b81cf079e0f14227845121820a740d1804f037e072418e86710cee06ca0e4c7610eea4a0406a8ef6837f0b5c5f084dc8367113c1e781b3007e035478041b3889e0f3c0d98f010c063c1a0d9c0430aca06fa0d1d0c1053a1144021844f0266159407b81e5039e0f140d181c9063a19c433b81b3037f06fc33541c98ec21dd494080d51c9506ce72e86031ca5068e2278449008601542db8c770dfa17dc2f98401210211ca037c13301ee07940e7805b00aa0f3c1e2806f0b6e31dc01f86fd0be615bc0d18cfd056619dc18e87610eea4a0406a8cf3089633d20d1c133078a068c6a18d07056619dc18e875f0a9a08bc06a8cc1150a34ea0d1c04f078a0b5c26e873f0e861dd43b1928106260c6c14e86772026))) (q (q (ReplayFast.packedGroup 6 0x21420e4d0f9142d070682a90dd0dc60e9c5be41bb9dae251a0c9c60112cd05fe0d3851d022d02de05b8af482a32e741118bc0823b25b437b8976816f28a454040b3905e05ec44740ad87f21d4a04dc34d06c626ba028c487104d011e1ea8033807e0f42018c4ed0cc6284408e8f790512345443381e7226d00ae71e8858800f01c40124005891e00140878f9b0056001c0f882a91eb9001e014802b091e125491e802b0086001c0028029091e00cc7a88ed6805700c4003c4b700a213042618007049e07948f082bd05da011c599818709f205fc0c9800101361c5c7bb81bb0dca02ca003c1c1000e00ac5998b89091e3e6c3098bfd0aca456429f8bff17a209dc1158286800f2ccc0c384f7092a12fc0158043089e09dc00380ad016e11ca056c005091e3e6c444817b1395001e5dd8131000d00ae13d802b166646a40ca8277036a0794599818709f212542618281015a0542015cb330aca00aa0e0cb332352001424780328057435401581a482a3064c04d4005896e00140e084fb02a22ccc8d484f909ee130c0da81630e2e14f2002c0050a29070e027819a838305440238b33091e12540148106816713ec24a84c304ee02cc3e041bb897e130426184b7043a2e8204dc4fb09ee026a0c9c1e503e612fc260817921ba16220bfc4c10986478415e824f03ca0bb40f9840f09f613e425f9147067a443c0bc8589213e0a8435f409b813623620a8c48f1f36184c27b845902a2087c5da80008063123c7cd8613006105460bf848f1f36184c2498c010376064c2b482db057e193c4548bbd09f21b04158870502a2045a0ddc48f092a011c15e810c82ff13dc2478f9b0c2611640bf8043030e13ec27c8495097e130c19e81bb0632023c293802522da4204032417f838200040e1840f043e130425b91590d1213e436181c10002123c5fd817f18220c945a8835b0d5a2b1c0028c12838707040009159091e3e6c30981c32352087c6058c01177a2fec6068b93082a04c4192891a838747ac16490d88383010c0c38319011e3164984852722da23620ddc4fb09f20cf419c8247213506660878b3c82af2e741138bf682a32e9c0ab8bbc825f13ec27c8493092a0cec19e83ad052d04b6000821d173900ce087892902f62302015c0290332010c0258047032a04b40dd802b172a03445d4402b891e043c0158033093204bc15a8ba302a222d2015c02b172d06ee2478493098212dc944864f0e0a1a2c0f983d8825b06540238043005206ec5c48b9f17720544096811706aa22ea0dfc1f30d1506ee0ca8047005206ec0978133170506ee0d983cd06be22ea0d9c1a71209068e25b8f04830b14cc212818504aa180406f4185884a03040c186790cca05ae43c821d02d5060e126821d131d059e10c8b9882b3059c6f5822302b106060c08183030a38b20b5c2231ac9059e10e815882b7087473041599a0e0864670413f84961cf209bc4b504461fbc09b8e2b0cf2388209bc6770cea388a081c2231bf503de01f8bdb23ce07ea078c12921a6012c02380ed9552043a06ec0e301ba0b2206fc53b043a086467440db993e231a069c2df039a0e6414d40c38202058202dc03f0252016c04386bb08a240bc2dc8b1b064e1c248c792d4817f292c35b8f60810f016c01f87070e1248dc02e90fd00c73e6c8fd405d80ba00fc094844f2436162c7cd8aba80bb00fc094844f243611448be8709010e43f45df88ad00ba48f480482cf086229ca02ec29d05563cc415d405b807e248202ac69d109901066b582191af100fe01f800500aa1c1c380870900ba016c1af8aab115a152c02080c300c6014427384db247a47e405f40638a96018c0e540c3811e426c7a887bf0a4e01143f5918f230e02fe1b290ac80c70d944284041800a0f3c41a90bb220a01048d183de80bb01747cd8061890e46547908a9e80bb48dc0e1919480b70f3c02a8005007e1c1c380870900b617dc373854b130a3e6c55e8061008a01048c7805d00c604fc85d910506fe1fca031cae30b9a409c4658d9a80bb1b9c0d892d50a42265402e899680c3016c7cd8abd130a152c5df88ad155617dc13a80a11ea220d4046809115c617344b38ad9246e0144227845108b612dc26d886d1de207fc96a81070d52073496682bb01da265402ec99b0b420db202dc2750fd6139c6ec8051217e4a147a88b4f039501462278512807f001402a83cf00b61c1c380852d246e00fc2738587243e05ac0608051130a2d3c66482231ad5014602d870700c616f4817805504ea00fc2738dd9246e1b9c1e780050e021c247cd921f02d601840e6852d0b0e0304289847b0256116c0e7835f017e01740288155174901461e2805106ca27e2028cbd518062ecc0288c08817f0b1c1b6882510aa0f82031c03f09ce016c38392371f36487c56c87090e020f3c02a800504ea05ac030866f12823764296845b039a07fc03b8025080e161c060842524b6018c27d814d06be0f7c26581371139018629684e71bb2161c90f80c108b648dc08e8ca1231649fc03b82e705de037c260802500ba109492d814d00c2018e060898515de2bf46648d6b043635e2030c36502de0d3c517405d8b7a0ccc1c0403f80b63e6c383870908b6015413a8005079e017401f80610b7a3e048178bdd259a07fc29080c280c31eec212833517024344290840b142d) (ReplayFast.packedGroup 6 0x66c20a804d13520c2a0c0c44b0311056e0e7829d025600fc27a83c500e207d403d81e713522b8430981810a8e0c2c2c7858d02b6185457b415b92aa0f6c291875f063a056a185c03f06162d1c1a88b74861719dc0adc15b1a2d058656c8309006642640b084e10896144a184c03f14990c163f58b7b210227fa17cd15709be190479542bd859a005a02dc44f0a2612dc15e805b05bf010c2b2866a857b00fc8a94191843e17344288d7081c70af492540bf9f36184a019c0bf01c601740198043031a02345df8024817f00cc02e81911b864acc2288565007e043c32880be84bb36046bd84991ac503b6222844b11f23e6c83940338e0e01740c8803f04ba0af40768f5f00660b7c17c871d15b2427c2dc812d0e2a038c195829a85bf00cc02e80ed1ebe097415e803f0e3a2b6491b909f0b7204b438a80e30656381414d814f05be004c56d8f9b20ba310208fc3a51c0a4aac08f42f98942168c30942f39cc63462076c05d04ba20e415e819101d90a4e14d801b23b1097602e8191215e434c8f0901301db00fc84f80ec8323103c30d82bf0d7649c480984a880bb00fc02e8191006f04a494985bd006d085e42f83d0832300fc0c883d122a2016a0c8c03f07a200fc490808f196a017447f8329042e09742fc85c5227e16c48bf8293205903de792872e810f140427d808680bb064401f80ad0e0e017490d844f0252054419987db010f0cc4970405d810e1c1c3848191007e14847cd845b013a017487e409d8e121c1c7cd845b007e0f4491b91510b7a03dc04e4087859e064401f83d115ba43dc42f8086852b1a8c94e4191807e24840c8803f12424a4c38d8c590a6e44bc14a42f1807a42ba0d1c5490345077e25f849317c907566ef81df03a90bbe36b921685db00146df42e985ce02b638080ac85cf1f0c4dd89b714aa0bb438382e905ce118456589b285db29544db89bb202226c423089b3090e4104174918d11721c1c90589b1090601ac2438c3519450ba608789bb136e195c4dc8da70a0a18942e682e90d6626c43eb8f6f108a4adc92f89b285cf3e6c4d842e5860a270c18588ba85c70bcc4e182f913450b7634689da85b7486c0da401182920ec4399801106750b6637f8a3b16120b6c5b382d9138a305479c855085b71bfc58489c506962d0416d892d05ba159c38f8dae85bb27143dd8dae85b73ce460a42d9892e24b2169cb570b4e045a168c48116050b2e47a8919070e24ba0d1c4150ae6068c2cb42c38ac21aec2ec882b25f9075e26181d685771e9c15740218e960aba007c18d001e008416542b581be180421242af855e4c0c1ba817705670abc15986f113c50ace15789c2856340447fd8487208241d2157c6ed0df2271c37381770ee224ba155c44f0a2d0a962aa85571e190a8e0c3818b12410a866a08d3d0bf634fa081c1031a390a662408b5e852f1204593428d8902120c5a942899e7a1b7c140c5b71055093e2738468849b03946ec922b0aa500767cd877115962c0c580801d0bd61bec07fcb0708c22c2a00ecb0115962c0c08b80ff003a2bc41ae8b090dce093437f8b0b08f21a4432d92cf01462a4a126c6e7002e2c1c38585a1134e0db200ec0ff022e007407d835c803b045c385801d06b908f637d91c2847700f4528423989ce400a034cbe314f601a449c423792ce087c1128df2846b1b04119c69d253908c64898225043231c2117cc2d044a306a116c6631689058e08c816304a63d9a10dc0431eba4204703421183160834667420f9bba08947284209896a087439042079de6089c69b41eb9eb627920f1c00b0341076e04188c9011107665e48bc30d922f2a0ebcbc305e21f020eac1d903c631220e0c1c1044e087c68241c19cfa087469841a38f4a1dd494041938c0a064a056d2c5015a49f20c2c6af102a00ba056c7710dfe02b429381a3030a0e9c1d181c11d9a2b5c29490550f8e0754286867520221af42ad8e270aba43e42e690ac83ab07041d38185015a149c0d187c70dfe145c24380c10cca072a0e0c3d907460e9c0c280ad0a4e068c82a87c70dfe07048c282750abe15a420d819703e216cc50b845f1dae233c47e8207123d07063b880ad0ad24a3c1ec8f9d074614a482a81c08393364c10f8d748383001437f8f5d115a0a6c79781d701d1068e82a81c1113e08420c2c0ad0aca15841f885d10ee241543e386ff030a22b422481a3149e48f428191f901d1061605687710ab215942b0852920aa04dc2ae87c70dfe22540e440ad815a003c01080171bb61dc40c2852d25be041a0c2c18703162aac44240ada0aa1f1c37f81d5251e475c7de8fa7231a46e48e383690baa404435e83d904ea4bc40e7847b090e113c2258a630c9606148b6840f015a076c3328cc5182e32e466181dd0385076e0ed88cb03bb0a8c1528c2283b71d3466540ad82aa087446b88bf116622f446580ac83ab07541ec41d7a1ee42620eac1d703aa07740ed853f22b2224c28a41dd83ba07aa0fdc1fb1e5219dc78f41fb8cf219d478e41eb8dfe40440ea897d000a1dc40e081d70f8e1b7c1d38f9d0a2e0a0c53189070c9207ac6df841a83d719946df8ae5013e331c10f8cba83bb1b6c93e41dba0221b748308f9d0c2507560e081d703aa22120ebc5d30ed21a8436e41d583821f1c37f927d074e145c243844f01823b340e586650de6)) (q (ReplayFast.packedGroup 6 0x340ce901100d22efc5988365069e060405b802b1f42457c98781930c723c1447584b9033e3dfc7a985ed23bd067e44d817111cd067608f80ad202201a4006819d062e457c8bb890103261bb4766419d815a4044034806703762efc456819f033a0d942e686eb0b560bd478f41bb815a404403484e5032616ac37685911e3e17340cfc0ad202201a428a84e5100a064c2d586ed1e3e089410f8e23176a3a6a0cec511089a4044056800d0fb20be491e82cf058a18fc0ce868b045a042426484c123e5067631785a90a5e15f43fc81d1011e0ccc10a88ff03b20cc44a141938ee24044557419182f649420c4c55b1062223419c41818e3223b20adc15b1d42089c689415b843a087c6af410f988a37246e582871b5104260ea8ddf02122804627410983c21e5a071ccb11e263c7c72d81fb0345026e04d85511389034e1128e1c814b158421b400d8f86003400a80ad014a4bc4808848701a6265c4cd899f08c22652069c0a501a6047c00a8f9d231a04240068de501c605dc48440e3815a1bb40bb890c81a700540ad86c4814b00547ce810f001a02b406980a506ca0d3c57f804707361242052c99d133e17343fd8369008d003600a8771001a00547ce80a50212148484e829e801b0d7c1a480151f3a0294056801724da06940cf90950016003401e80e9021e038c17387a9008e09c41cb818111ae08740ee4181961e22dc45988c30eee231a0b0c2b50681056e00a8f9d014a005c326864f0a62375208fc015055503a600a83d881c702940cf81a50016425407180e9046a02e442f909081d302940cf81a5001649c4285864d0c2e4ad427281bf07a5038e052819f034a002c84a9013021e038c138805b9f02016c10940e387a6217c42b40a5802a02b407180a50ad21594362855f20261d9429385251ff640443b885f10bfa043c07480d30c4a2c4458e8461162903a631586290ddd038e05285690d0902960528561002a1dc429080a50ac215642e880150a2e113c3e1813701a72c641b2899a814b005405280d281c3091c02340a5a1421f0c28a84b70149034e29280d30ada0384226851681a7149406980e1854e281c4429293015a04fc30086051215034e7ce85270a4a02b415887c30be219348af8c591d9a064c3f640a5802a40443b880ad0b56011c1ec801903ee029456b82310266252204bc911044e087c685409185f6484c4e6405d9c2e314202dc43d169501664e389a3071e255a026c5d904ed00ce2e786350c7a166a00cc527256a025c04c873910c6140c1d391dc802b013402d8bb5007e0f44026805d04c20e641d2805900b607d40198903020a005402b805903ea00cc01f87090e0e00646914015807e016402d81f500660f44026805d04c20e647ad83a7074a103c0ab87090e0e18642ff8503012e053c95a801501c2038c7e2842280bb00fc1e8804d0066016c5da803f0121006633b80190bf63b4a02dc03f009a00cc94987f700b30164019803f00b64a4c02e820307a207e41cc83970afa2efc0e6405d80b200cc01f805b2526013489f825907a1016601f8059009a016c02e80332526023c96080d281c71c1c8c791cc81a71c6c64390bc815713cc7ad40598e120134019803f00b64a4c1e888ff0156478c33f8f9b00b102ae94987eb1b79016e0268bb5007e00cc026805b01220f4202dc03f07a2013412f805b186d02761138c208123055c39c405b976a013601f803308da24846aa82a3009a22a42b482bf081e1c2405687071eba016c04691cd11463cbc4108b72809b013401f803308da248402dcf21089a229202bc36506a20ba2026c03f009a0f44019846d1242010c6aa8709015a1c1c05f8f5d21023e6c7fd80911e5e114c02b81e90abe07d43f484850b4a09ac29886a9073600fc019846d1242010c84081910c4d015e019803f124211b47cd8f5d0e0e1c241e8805707360c1487b8abd14a606ea02bc03f0066248405f87070e12043c02d8541007e00cc02687090e0e016c23689210086420402b81e70c4d016e2e68a531a45015e019803f124211b407180bf1ff6010c840870907a2294c7568e6b1c7e3a9c6be8665064a0b541cf839916410136087803f006611b44908043227a01343848f5d177e3e6c87b808100ae19f452989f6809b00fc019846d1242010c0ce8f5f227a27d416483d1227614a429385250e1202b47fd8f5d177e22b48408f9b0be2047c15480d304ba16b476b81390cfa09ac055403381d20134019803f07a2016c2de885f21ee1c1c38492d50e3a15c4166809c80b71c1c02d803f0252159409680e9021e013438480bf25aa2aa452580f102d103a607485bd02b6174c81783f082b700fc01980e9157e123c35b88f925c20cb41e840e980b600fc074812881f3399c10e8d1c81d33c8422588a4809b03e402d803f009a23a4094816101d103e6026805b006600fc0ad812902a216f455f87090e0e3e6c326845b15b238046f380f90a02025c1c0885f23aa043c539862b102903e605680f90a05058604b821682b742bc8f092ec81d3016c0268033007e04a40a88abf0a0603a435b8ad901f307ac19783d0809b1c1c184805b007e00cc0b0810125aa0b1c84f804d03da2b82026c03300b600fc184816101fa040496a82c7213e15940d084270e3a16bc2dc815b039e03e409584f50b16060487d89551586) (ReplayFast.packedGroup 6 0x113c13b8341055e1c3c35e80bb084a1be42c7887e8003070c2e885cf021a1aec37d8001001e095c227844b0a1e121c13d848b04ee45f401287f504ae060c02080df009205ec5f6830f01b501265918177124e24bc495846112490106128848503fd00967248df1059e27ec39a400f83861aec0868041001e3924163806f0a25003e02080250386000435d800f09fe051422a80490fea2b74083400f83861adc0008025025209dc0328ce302ce1bec35d810d1f9e003c0f683b701be180c21290f90a62018a007c6fb03861aec0128167021a1adc38a917d1f9e0004094827700ca09ec67185cf02b23d9c007818300e204940de883c80e32bac0bd829705321204181892680cb05241d8833a8083070c35d82cf021900960e186bb021a22b40e882ce80031bec0e186b70d7604340588001004a09dc0948b1b04ae06740c988ad1ec20b3413b89f3025203040a78fd9065637dc4f48379019a13bc020402583861adc012844f0892175c0e180250d6e1aec08684fb0319009637d81c30d6e1aec2e885cf021a04a40b3827b00ca06cc7f0807f029606d42738dc71be20b1c0128291036e046c03883ef019d01fe08681c30d6e059c37d806503663f84094827b01621aec2e885cf0fb6450c19d898719c6094c147829107de2204146812904f604340c182cf016e1014421893105fa0c3c5104065825209ec00080df02ce02c437d81c30d6e1aec37385cf021a1f7c6f882cf058e2ab441e80650026002c21f8503012609bc170806f0af60ff421281ff0c0601fc12c8133050d01be27384db10b50196336812904f601bc12982e1016e101403281f720bd02de01280fd036901be13780c50179000605886fb03861adc35d85cf021a17dc2f885350b0615fc2bb8001025209ec12a806f09fe10fc19d81b3202a3bac3e4406f800204a47bb81c3016e112c03740b783861adc086800102ce140c05886fb0bee04a412a827b0b9e17c42c085770afe160c35d917d08aa3bd428784cb016e06cc12681b4816f09ec8f480b7024e40ec0ff40018df602c40e185cf0be215fc2c185310bee1adc45681cb098613ec58d800104f6095480a833b053608640eb41cb821a070c35b86bb031b0c9c16740b18df6070c2e78487232a02c413b85f3025207ec5df91de8163070c35b86bb0ba2173c08685ed039622b44a78f531eee02c458d819d1f9e063429c861d029d072e243843b02523ddc62e41c39242070c11c8703050a0a7c7cd823d047221cc4908885021a09ec13b8aab051a097448b86b50a1e3cbc4fd8fd90462373c06581cb1eee08dc59185db181d0a7e142823d04721b9c0da84e71f360a3412c828782de2aca142c285047a3e6c09942859f3608f40bd8239124221cc442810d04ee097435a8f2f064e3f6409c8bed02fa03da12ec6c31fea3cec34c8a1521f108e608691c31d9a45d4157420789d216647ac41fb8876498a0d9c7c107820562086c10d040d058e0be88bc827b498427184350be1043609e86bb0366043490d8520827b06cc09e86c31e761a642ae413d9242003413d813d0fda07dc56b8873110a06cc35a868306be0c9c172823905c504f6490800d04ee043448b81b3027a49841aa835f1a0504f6006810d122e22140d98017027a10ec2298045124209dc4428603046e09541aa834906be01544d7413d86aa0a32086c1b3001a07ec23d874b0a1e121c245835f04b204344428873001a095c13b850f0e9606cc12e811902c604f4280832684bb0d7c1728ad6821b003412b827b03f606cc1af848b090e143c3a5847b0d761adc227844b1f2a059c3ed8259028a148408c813d021a01dc8364259836a04cc4e389c3137e04444de42578252113c4904167800208740b341b3840e00340d9812912422c6c22784510d6e3cbc4f981a71fb20b449018ab48367003413b825724c2121c0d38b0119d6486c0d94257801a095c0d38b0284af3e6c0fd800d0e96095c0d380fe84af069c5804207840e085e0068964840f00340fd869d0d821d2c15782ab0681080e46581ca83f702b40fd89210252113c46a41fb802e08f494785cf058609da0c6c18d057907e653f817b12d507b612a85f683d32c945958b2708c22cba0f0cc9b02f62a3c5438a8b08c22a220eec4cf14310746790921b2479070e11e80619f36121c21d9195243e018412b9248826706d45f78c9d09ce486c23d8c970222212a07bc8bd117e118446340bb8176222a071c08701ed00b60e7827103e607940e8820701c600b41138cb11e263c7c0e18e5a805b35346af8d59186633fc2a78415005a013c88540e381c6089c0998c3281c732c40718131081e37420e8c1d115e63a447418e3903aa4a0402781a30ee6066c2a6830307d107666a6821d1d21075674d821d1ab10746002856517b210da0e6cec51d76104c642400781ca001a0dfc0150e1506c68088b4d086621ac64a419f98f2067c0bd83651829067e0cf86a309ce3ce437d86bf0a2208f42b081bb089e1bec87581b083770ecc9208846836305ec13b8a030182027c65e419f98f206d20c0c40f030204a42de815109ea158435d86b917b2380c97088470416008495a83d68303060435c840f03261efa0cecb1b064d064e047808d16363d820c0c40f014a40bc58d85b9064d02de3ef81b11ec6145204dc479050a026a034c771015a)))) (q (q (ReplayFast.packedGroup 6 0x52445040f1801a26f4070c34f1671036e2728512819f1eec59240c5801a02c40628b59137a3e741b18b010e164c346da40c5801a26f46da800d018a033451989bd094a1eec0848b00818b003424780b116b603345198091045626f459280c50ee2129482286e71e422c04051847b069617747b48b390fce1a740a487410f0e23e4233843908c601fa058c00d137a02c45ac86fb01c102c600680cd146626f46da800d137a3ce40674091801a26f4048816f12b1024600680b116b6041c4e680f101b62b3443f810d018a139c97989fb094a21f459c8091242a2d54592869509a24a7a086c00d137a0d7c580410986962ce2058c0db0df602c2083c74b01b503c600686e7057602c600680db159a21fc94791c30ac21c3c4ac8fef0161036e00680db159903a64de80e18ee236d206dc0c5001a03345198b59137a4bcc067c353167103360068dc0818b00344928177137902c6006892502da26f201fc3b30df608f49478561007d0296006817b12b205f445e80a51e720d1c4d840ada5ee13ec17740a58ce21aac041c1bf0ee101fe0068c4c80a7164c24184188047008c0bb8f9b001a008c0bd88e309ce144c006802302f6238c006802302f6014c54584e70ee21c0c546836314d605bc4f787bd20da03f459a92cf06a607e2029c00d004605ec543848309ce014c24381111511014e7cd800d004605ec547800d004605ec029880d02de05dc4f7862d11c5014e0068279001a008c0bd86ff151648542d58053151a1bcc543800d14c2120c2d08ebd090e2a22029c00d251e08f4139818102a636e2011c00d101a25b4011805300fe25d404189790df63694808835521fe069c765886104e5020e00680831162139c363807f1f36487c0f04083801a05f44b6407f8e96008a029c00d12da014c4ba86ff0de225e2029c00d0df225b2011c00d12da014c37f8975004605d4132894c80a70144006805312da05d44a687bb001a25b44bc897102ea25340fc881302fa1f9c7cd88b10f0e25bc64d8a5d0bca2472028c00d00a1014e006896d02fa22c41e6800d004625d44b6811d12ee0d640d384e5101a01fc0ba80e5129a04643de85870fea4b3c97981c501fa014c48e8279015e1c4c758826719ad008e006802312ee25b433882ff01061c2c4bc837714ca3e744b9408380fe0034041894d12da3ce40be88b0810700340ba896c80ff00340fc8dd312da0d1c4bb4061807200f49494047801a340a01bd29318b22482016c00d0369008e006896902f629e200cc00d05a5005601b8e02801b0054006802300324634360915f0d3600b421782350ca62404110822b04e2092495781d30ffe213a016c0190046003a00cc00d0046006476680ad0a2a139427387c48033006402381650e71006607080e8801b008c08f800d0ee2018400c802d0b7a029421b8213059e0fc487b402da46e02b48088023005a16dc0b087c323f500b691b8f970be6058200cc023023e018400c9237015a40443b882711f2200b41a0842502c218242db85f1090e338a016d011246e3e4404185bd014a04fc122802d026e2d340848aa3155e2a6443b863280330f5c0a88129003210da030c771001a047c01192df0b9e003c03083d702a22f6c42f87390036082c6d140618046003c0238fb70f3e0e6425b8738809f359c1128d8c805b2d942e9402380c2013c0168f5f062e003445280230aca1f0c0d08ad925aa03c413a801515d2011c1cc826280471f0c030804f002a056c01680ad062e2004030804f002a056c23680ad001a00b418b818704ea26b40118a5680d3089c3394061805a011c40380e8809f2ed400a8771002a00b489d8569227a1f64877831700d240440418184805b03a40068197018a011c016811f03ca07cc0028043015a01fc00a8187176a42047ae808d00c2145417681ed097212ec25e85890436208c027402d808e03a40f281f103e60014056807f002a073c0068f9d032a02fc062877120221f0c04e873903da02c496a802d1292033403580ce819b033437986ed16f1033e067860113f21ab465440cf98e6087461740cd96ee2dd2016c04701d2031400a8f9d039e07cc0f881e5015a02fc002807f0e7200340ca9011013a07b4058819714961dc40b4802c816307040ad88290cf202c2062c00d032e011c0f281f3015a00540c38fb725e2010424381ed13cd02de28186b9149502c63028601195a3c3c0d18e58813b43ac243843b09b641ca02bc18718ee17dc3a38a5b0a85013e0568a4b00ae31ac2df8b4d10a227e40e48d9f0c0a366a01fc6a3051100b60f281cf007e00b4102821d15e607640ea8cff1a6e33540278131033501fe13880e880e31c7484f85b90b7604b4281406f9902087c6314063813a3202024cd7d043e35c2020c82d005618e435f402b905a150c36040258cee3a8a007c025001e0054086802b231a4b7c808811f115a2af4490915f00c248f4118806904e2468c76b854b2536080a015c0ad001d009600780ad001e0054094810d231a00ac9788487008e07b406f816115be09c44c2802504fe177c2ee8177127d0096060816b02ee232a007c10d000218f40078fdd1fe6390a007c7030003070c2e8810d0002003c01281290682059c13b8041055e1a5c0dd886117ae1f6a020c0010a2d009600082ab0385003e0008517000240440e185d104ae) (q (ReplayFast.packedGroup 6 0x2c220a9c00d15e1053e00683be8297003456a4145801a2b0209fc00d130104de0068956826700345134131801a0f0a097c00d078104ae0068b0a824f00345a14125801a2d0208fc59f03fa008a08ec08d0141046e2f3801e804b12d410e8209004a075208bc9e71eb10436274869e81d31ad452940e58dfe1bcc00f4091801a26cc0bd8b3a803f007c5f680e4803f007c90e80e8803f03940ba801f01ca05ec4c485df0122039490d8bec82133e6c03f409181ca05ec00f8989012202a48058107891601fa048c00d0f0e1f9c072817b12be007c4c4848b01220acc4f19051048618da07ac0eb01c103c61fd8f3f2022138c2f485e30dae1b4c039808b0126403c7e791ff092620ca039c89700e6124c1f6853881cb00344e181771256139c802800d138605dc49584e702de28e400f8ad31f36487c03f805301d22db42f287870fce41447b48acf167d02b600680eb2441007e006801f015a039451c80eb9f36014a072c00d015a263205dd28f047a1bec2b085d8815b007c5f78f9b0121007e006801f02f60dbc006801f02f62fa400680ad167e0abc00f817b16da03c45958ff10fca1f8407580e50176139c90d84a513f60b740118f9b090e01fc07484cf0c3d03c6006801f02f602ec43e8be881d700340bd834b160d007e00680bb138603ac0788bed01ea21f40068023015a278c157801f0fce1ed47cd82f50c1e17548ca8aec81eb003427389c3015a02ec4fd834481e3120424180e9101601fa075c00d061903a600689d502f62d7a072c00d01ca270c9108be881cb00340bd817d2442230a070c00d104d02b600680ad02f60dbc006817b07621d045f440cf801a067a062c355034d02b600689c317de4bcc5f64053801a01fc01586ff0122014c4e289c30de602b44c080c50b4226fa062c00d0122014c06788bb015a00ac4e286ff13861bcc062807f090601ac21d8487186a038465180db8db21b5420140cf801a014c04880ad130200ac4e286ff138601fc2738da11a3502b6006809100a6206c1de8587001a024402988bb01d626fc01589c50dfe270c379807f09b21dfc3e6920713460d9c006809100a600ac4e286ff13861bcc03f88bb01d626fc26c877f0f9a481c4d1812508fa0ee40ed4053819e02440158053001a1b9c0bb854480a70034048802b019e039449680ad165a139c37f8b6b05b201fc06d800d09aa02cc1fc85a115aa28f4011872b1932014a072c0cf001a04ac0158091180903866478321171d033e1a980c48123024437c80c5068e033c0bd802b1356316c056c3bb024a02b2067c00d02f600ac06780910cb20bfc062807f09aa0c7c04d858f1f621f343bf817d118a139c06d882f07f20bac30f898b147a008a06dd21f13ad033e1a380c4819b32441918c6e8057003437f86fb0ee2033461c800d019a1bfc37d8771251e08f42b086bd0d2e031418f80db0e1e173c5b0800104ee20ac0678fa70056160c2f390ef157a080206dc00d01e9033e0068639000243042f340cd8df61bfc04886bd0ee2401c37c807f1b224c42062c0c511b6033a062c0cf019a05ec0628f3918b5033e066817b018a26e40bd86fb0ee2033a066c00d067e031406683b50e82038400680db125903860bb800d138a036e01f85c0819b00345a089af0df61dc465940c5801a031437f8b3f019a26bc659800d09ce142435586f309e2003403f858f09060464273887109aa1bfc2d08ac1077a1dc44d38f67250a13ec28082ef223a1b945638b3d0caa19ec3e787cd01ce1dfc91d813a819b03140bd80cd024a0eec0be88b9015b139c3b88f67015a4a12067c17d1171033600680c50dfe2cfc0bd807f134203344bf817d1172139c37a817b0b42487c4d940cd801a031437f8b3f05fe19640bd86f500fe135407589b308fe163c2e68fe6818b1eec3f180c500fe024426a86f502f63ce42ea858f0e6e1ecc3cc817d0d0222da062c00d1e721bfc61c800d0d263e642ea90570dce3ce403f80c51176120c2c7860f0f661eec3cc8feb13450316006807f0d26415c37380c51f32175479c8e8d076a05dc241858f0b42183c49387b30bd21e643dd90bb121e2ca47399208818b00340cf800d09aa3ce445d898100d603ac2c785cd0efa26fa052c4831e31024637f800d012202941a38b3e814b3ce45f6409182f61bfc4f086fb0ee22faa03fc00d00fe02440bd89d102fa05d445e86ff1fde273405289ce80ff02440bd807f068626c203fc09102f6031400680db012205ec08b80cd0e96273418386570d3a486c23d80cf12b21eec0a492f30e8227fc4d289830146177442082ad0fca1f9c10286610f0e261c097827d08ce2d24259807e81b702440bd8163001a02440bd80db25e6260c3dd89a5029227fc072881f019a1b1c3a584e72436273454282ff03521774011922b015e300c1ab40db801a036a062c0c51179036e4ac80cf82ea0242066c09106b602440bd89ce818b05f404840b18c7a05ca048c00d01d200344de80c516aa033451986e701222c046ce834b0e062ce44e68a83019d024600686e701622d6c0668a33012226f406d807f051a03c43858107164a3e3407041078bc202a495487af0c1a0e347b487e70ea2087c12040f1801a024437380db051a02c45ad807f0bc202a495487af0e0644345ac40db890e036c00680b1019a28cc38580f10d3a) (ReplayFast.packedGroup 6 0x7143df8f51004e011402782450e96122c0ff808f0f7e09243f48c83042a4034016404f839e09241238245009e034c107845325a201743ae843d1eb602ac2ad86830312084430d84710b3a463c327829d19b206bc70982d7078e00320b1c24b038503be07781c28297052c03f415982aa02cc10e8c6c821701fc3a5810a82ab353c10e8e92829f1c0c085414b8b1e40a400f40ef890e03ba092c0eb0ba220b441b8767176d03be21d80ef001e0014930807f024607140f98124821b043459b4125a052007c2f7826f014a163c749821f043a3c5416f8d4e824712bc07dc48300fd03be125824908e903b630986452025009600781f308621114228856b0476001407580ed106e02dc34b81a7040e09bc01240eb830e062c00740e7838a07c40f98430816b07c40e240259c8a009400f40b39a8a30a46a78431052100c601880eb09160382018c031046e3ba4091403180fe052c09180eb04c602d40bd80b308fa00c40c680a90bca4aa43c387250fce3da40de80d700d6061407d826481af02a40aa80d68063133c05a850708fa03ac059812309ca052c131817b09fa02a42f2858b25521e1c3c687e71ed241440de81250faa188c269849d030a039c077803102b1052e0758274824702d40bd8265016a05ec056821281d702d40bd80eb04c902ce05a817b0296048c13d80b504ea098c0bd81bd02de08c424080b3029e04941c1816301064c3490d824f031a122c011807f041207720b1c0b502f6084a0a7c0b502f605bc11892f30425048e09180b502f60992091c0b502f6052c059887d042502d60b18c5b016a026c2738123243e08da05ac1e31316058c0ba8231016602d479c8741259e098c1b48123046e07840d6412382c605d411887bb13563ce4131865b0de2078c4c586d10fce1e1c7cd85e500fd02d60f1898b02c605d411884e70166053c02f828b0eaa41dc13180fd1b4e1bc40fb8663016a048c11b828706f507de0b18175015a08c20a7c1e302c605d411880b3015a1bfc0a7858683c7058c0ba823109ce02cc97989b903c6008c7cd807f00a601b413183710de207dc43e89ab1fe21f943cc872b003e4c344ee84cf0a26487c23d8a19046d07de0b1817504624bcc04d41e382c605d411892f30166139c4fd809a83c3046497183371f1600ec05741ad803e06fc0e3920b00fd05960f191d881ab248409485b904ae064c4f98fd901aa27a2033d29300ce34d43fb89208217163c00f4067a52606b46fc8f9b00ce094465a8921252601fc20987a1088640f44909293011e1efc162406780ce2484949808f046648fc0b2807f03c237e420a867f021618e431e87e9101e16aa085c9212526023c08541e1a0ea1b0a0b2d29302ca06b60228dbc82cb06b403389212526023c11986c30c8618e431e848b12424a4c04782330d8637e465a82a30eba22042718164835b4a4c49081ad011e08cc31e86c2835b00dc00f8f9b00fe1fa42c7867e82cb1e8469a841300fe10c42ce8ffe80bb10c403f894502ca089402e416590923c2a069c0d31e3501de0b283650309001e03b8006835705ec4d041a9930a05ec10c404d8df601320d3c4f90a020c02085c2330d8503fe39c872c819b096c61b40559e4202fa001c1f118562ed40e181f1005e43042b280431916079462f81cf030e000c1298c3d089e2dfa001c22b053a31bc1e680cd192223c416b80030d8e01540d687430ec61db428f4055992200bc2b78575194e1da42db8055105a20f41104003872a1dac23781ad0356146c0018416810b034410e8c6e80031d2c0f081c31f3600041258247021601f409081c30e960004125810b1f3601fc241826702de0962014c5151f3601fc3a58fb303861aec35b81e1038a07dc0f98001048e00b4650931500520214970824d034e03fc0d4426789ce00b20f0d195243e0784916412180fe007c1218461033a121c133921b024222ba148c41500fd0a3e094815117b10a36083851285131d2c00f42879f360fe403f42858b1e01fa0cec19d02f6256a140c23d251e158437d8fbd0502406213fc275003e06fc86241a393b205ec0d141e982c205dc0c0400d801a07a20bfc00d02fd03fe00680fe84b3003412c4001801a00020c8c00d03210086006802084fb003423c404d801a013213dc00d16ad0166006805884f3003416d4277801a0b4213ac00d0575093e006824e84e700341464271801a0b2a137c00d055d0076006801c816700340594267801a33aa132c00d1829098e006865e84bb00345734255801a2642128c00d1799090e00689628483003438b4239801a2c8a11bc00d13ad08c60068960844f003463e4221801a1f0210dc00d1565086600684ee842700346024209801a2ec2101c00d140507f60068ac88243003409041fb801a0e2209ac00d026907e600687848137003404d41ed801a0daa0f0c00d1eed076e006904483b3003491c41d7801a47f20e9c00d2361074600691348397003441d41c5801a09ea0e1c00d04ed07060068b2e837b003459641b7801a21920dac00d137d06ce0068b5c8353003458141a3801a2d8a0cfc00d124d06760068a3483370034593418d801a2d9a0c2c00d1259060e006890e830300344974173801a26ba0b6c00d163d05ae006891882d300344384167801a268a0b2c00d1175058e00689c482c300344e34159801a))) (q (q (ReplayFast.packedGroup 6 0x1fc0a785e6801f000c0008009000a1a740078011004204b47f04021829a159401e81a103ce13d42de80950132082c28184c103be3e6c5ee84bf1ea64b3c02b80cf169e2eba008c005001e0bc401e869d0002002427a85650342001c0088021000a003c178800300020024570883f003e179c0a7810680233e04008802c80433e6c001800100fe052c1be400f801200040078003001200046f3848b0215000e000800909ea00140fa815102520a3c2de8021088200941058863230200142158001090e00fc8898fdb04da07bc0014025804200142158009000207d4094815116de4b845ee86b72606380a010c009000200140fa800f8246040a004c0050fee001401c800101d6003c2e8844f08a211240fa82f121de002405082df011a3cbc01980b70d2e09bc4cc801e801307d47cd807f09f613e45f88bf308222fd2002c021004a1aec35b8009000a0004355800f03263e6c03f8451089e1efc24182271d862fcc75b8db701c603cc75240258012001400080671242023c05080c5008a3fec012848b0f4209dc1af8046804b00140048001158a008438180671242023c05080450d6a32d4193918f093e01fc79b814f0cfd00860048005000200843608921011e08ca010c2ab0013001400081290012009c5b74009800200149498055088211ec026828f02a213d48c0848b007e008438180088043001400080211c05001601780010582013c0208025005e0004002846d0d6e172c561812d006a1b9c23d84410fb6460461b92d702be03441798d0106460f24048812703f24aa443d404f805e0136000804c808300040178025006a1c0c020804d890e0b02020c2c108f6122c004c50f04b205bc0904005806a00bc01280010e06007c027800500821b0c20782c113be018c0ab850f009a30dc7ba870c800b013c0128703006a00bc00085cf058215942458487186e02542e1852b23b202f41b9822b04be04840048c7b02de06840d2800502263712027c02f004a000402786b700ba110461b80950a56476412f815c80bb00bc02ac0010581013e0128703003e00d4017800100c60104361840f02760b04026c9df091601fc03580d1197e03da020c02f0002009c11940358df60092017c025000200bc22782df1f3603ec5f9402f976a00040378043019642040244025805e2ed4808802f030e000403f80250172404c4f6874b0eca2eb400591d9046600fc35f801f04de12ac2c78eca804b01fc0178001006a3d7c5d6856502ca20fc56f8024806b065c0ca802f000200d46c180950b8608d48ec8f81046608fc900801104be3ad46938eb10796027c02c4035832a02740c380b1032e0104297802f000200d40768bad0d7209bc3ab882b04023d2c36e4035a51e09ba017c74b000200bc7688ac308da404403f85170896255420a8ae10d7a09ba017c04313da061c058802f0d82113c224811d0c1500be0008697005e4044227845100fe09bc0e6402f800200a61378e6e804f025461b40258046007c0368594800b04fc108823880071d2c2d540018002003c012804321020154002807f0006000405a874b003e163c01780cb0391009602a8003000220a4002807f047a1d2c0a7826f02b5001600081c5000a07cc00740058916070c0e280030002048c04b891701ce08ec55580a1000a07c40f2856b088e3cbc04688370d361a5c09e81168007000c2458001001e009c0e2819503e607940e180031666001401284e300ea404407585cf0a02138c7ac883d0862111435d80dd0df60bdc09e8093029a051c0978124800700040078b330b9e1744075807f038a07cc001804d009d000e0e1822b0002003c0e281f303ca073c03f8027053a2ccc075844f016200a40a780851a5e33dc00183cd006a032c69e8241198900a600f80eb00510156000800f03e60502027c07f024605540ac858f009603b4086801e809b00040078027038a06540f980050ba20bb433586970d72391413780a5003d00a6430826f0b1e0752013c001001e2ccc10b8005024643048098fa9004e01fc0ac84412302478409c802c804f00040078fa9215e122c11d4001804e062c0e1824701761d2c137801f0052071402785cb049208140778123091601fc2c786110f621d3c000818f166608a404f804d0a1e01e412c404d9b32031c65540278316070c12380bb0e9609bc00f8029038a073c0278249048a08ac0b18123009a023c7ec8bb508a23d443df8431004e043c03f858f014a30ec70c8f171c9e1aec15282b7035d0136124812300022ccc044805501ce02cc03f80c7187500a63a581c3048e013c03e82790386091c027804d0a1e01f4014404d809e156424585a50af214c400f807f09aa1104227858b0246070c123818b009a172c13786110f661e640e281f300ba01a45d58223179501a60278087038a15640f981c3048e091481e80b70c42085c52492dd059e47a487b405d8b163c9c02e87b90c4619ec0e9817b0fa1017606282170d9e074c906875a809f013c5da804f038609241238163031603bc09181c503e207cc3a580bb04de01a415083c900ba01e401684e721f609640b7821a80f342ec41a8195042d017602580bf106a36ec016404f809e070c1248247031607143a5801f1ad20324065822f03a2281c142807900f620d4016404f811e08cc36086c3024603bc0b181c31fb2) (ReplayFast.packedGroup 6 0x4804017401b891a135432c8e73022a1e4a00bc3b3007d00462b29136801f00041b28030801b159401c4005800a05f40bb8172800b00840068031003a004437f801f000a013c026817302ea1bd400b800f00be006c17f87590e61003e010801d002201340b98175002e003c316404d8042007400886ff001a05bc028400580420074008800f00a605cc002816f009a005c77189a680a7008400e80110dfe00340ba8051815a005a00ec02109ce007490f8090803b008400680310dd61b1c00785db003a49941b48587002e05bc028401d803a196c00d84ad00aa0fe42ed848300ae007c3f287e70fc21e1c30f84650bca008c053804d2092005a00ec5db004201542418057003e003401886eb0d221b1c00792b70d961f9c05380a90f6a005c026860f14ba164c00e802306b2014a02bc021001a1b1c3388082801b00842738513020e00842738fb300221d2c00f8513001a121c04840558042139c1464053849e095200ec02102e61b1c00784e702de04cc08c800d003e00743a5804f0062133c1b1908904aa1dec127861f004501460fd8016809f26d40bd8198809b25fc0bd8144808f00040384045848a0332020c00100ed00fe9208686807b000496a4039800210da01bc00118ed00d6000902e806700042e9401980020062017c00104a100ae00092368053000456c402788120202010c16b02f622e200dc1ab02d9005e1f381328023049c0bd89ba801f05a40bd8816801b11f40884005800a00b490e8005001a00ca002c011001a00140bd800f1f3601fc02981a304ea005c048838720a21f9c3da8177033e139c13981c72146363c00f40178f760012007c00d002205ec00b81b3001e001431180210916404490d819f09a61e347b78027200e0ebc00d8030804f1b9c0d1905101223dac7c681be8043188c006801102f6005c0d9800f000a08ac03f8053099e068c0d485f704ea00843c68f6f20a202447b58f8d206a09fa010c507002200340bd84d3093a1d640cf4017801a0044007800507e6050c048801706a600c200bc3f3028602447f990070c8a007c0d183eb070e071c03f4011890e004437f8005001e3fcc0704011800a0044833801f045609d47cd848700fe00040df81b10149004690e87dd00a60144029807f0292003c002822b02f63fcc00f81e9038e05dc138400f8002003c018836302fd003e00680050f76064400287bb0456017c00b817b01361d2c3ee801f00fe161c1b481c702560d2c093400d88ba08ac0bd800d043217dc00780a90182070c6bf400f801a05ec0028f9b00fe11f413a845d045608642d080a9110e13f400f87830f16162c27287890e4e08b40a787d50062188c284836306a61eec0eb827d024e190436580d7033212b424d400d8dfe007c00080310de60042002c021005a00bc015800d004208ac273800f00fe009c098816f1f660012013c16f045605ec01a8027005100d60bd81cb050200160bd81cb0456122c002817b026a08ac0ce80c10406177c24085f4801f139c006802f004a00ac010822b006a003c0f680cf004d00d6017801f004a1684010822b026205bc0ce843b21d6121c06d400f803e071c2d084830b1e1024334817b02de072c121819d0502007c00784871e0240d477d402f80560094010800d04561bfc098816f0dfe009c1218f690fce1e1c3da810908121bfc12185dd0456120c443860d033a172c243828310d63bfa015c02b004200b200ec17b0bd64c3400e803080573e6c0128021001a00ac00083e300fe05ec018802f240a188c01a801f261a007201ac4830cb2163c2d08fd7141a1ecc1fb87370baa28dc019c16f033900be0bd8101003b0d8c00e402b82f6030c00e800106c600c2014c7dd043217dc06082031b0d009e1c6838b0485009613a86ff003e1bcc00080308043008437382752022014a010c00d06ca00c47cd807f00420e340e38288804301fc029817702f606043b8921b029e13f424381a280370d4c048400f8c4618949478030801b3e6c0fe807f001a05ec01581c10906003c3b88703029e007c3d68369070e1d040b6400f82f6003a006c00d03fa121c07a400d8062003400f86f302f6066c008c5a1021100360fe817b00620d8c0a9800d001f05dc0c1400d8dfe07040db822b0f7a076c97180fd014602bc3db819a800b001483c800b003603c2002c3fb0912138c8758f3f20f21b5c8db82b90bc617a40394003858e216c16740018002000c0079293000a07d4082800d029e0422007c00d0e06003c0478fd90009003e00680050002000c03089211aaa07d4050801f01d23cba006c0050002000c03086c123861b1434d869d006e10348ba800d120200a2006c003000a000403086c50d821a6c34e8037081a45d40fa81051206007c33c80099db6349a001c011001e16f410a80950016471c7ad80030012001400080210d6e1bec38192e1098212fc249815102f249cc2b281a103ce3e6c0dc826101b23aa41498bcf00190086002800f002216f410a851509c6139c5ee401180060024000812915c2004407c80210a224104271807f0c2610444aa40218d760004004801100062b848148427003e254433b821d1a2d0046004800102521594002803d0342000c27a80110d361a6435b86b90b36046a008c009000204a400282f100062b8409684f508961f6c0588ef5003e)) (q (ReplayFast.packedGroup 5 0x486c001800101ea00b2001c013001e000401080050896000c452801522f9000e0028013001e0034001800700660112003c0010062000c1ad80050026003c2b2800700be00e401e8426800f00142b2802f0032003c00984f5001a107c000803106b60014009800f006e121c02e8372800700140078013001a000c2b2801103ce011c01c803704d609a4895809302be121c05e4003803200142208013001e095c0a880330b7a2be401a8029000e000c2c78106800f0544005803b16de40f41664003803e00041638003010e40f452f81ea800b006400780132526005c0fa810500c20004010800902ae11b401884f5001a041c287859306a2008c0028197041a082c02c800700d1005e009800f00c5004e007844f0026023c05080190086019a009c44f001e095c0218013014201bc04580cb0091004e007844f00c2028404680130fee095c94a8001006200340838487004e4bec1a8801906b6065c4ff8005007e005c02a400f800200840078107038a003400d8019003a0004018835b00a6065c0ca802f090e008402a8017007e0ec40328e8d02923d9c347804f09ae010200bc0010062029c3db804f002e06ec28781711bb2010200dc0010062012c012802b089e006c24386ff1d3e037c1ad805c80970094015844f0036041c00f858f084a15648804025803600340128ecd0096041c24380010a1e06fc01281c50062006400f85cd06a20d6c26a858f000a01543be83b30d4601ac12680408097003401281c5039e000423d803100320d441ad829d000a015c02984870dfe017402a804f221a1a443cd401b80020084007c02f001a082c123824b04920714000803100321734900835b00a6003c26282950422257402a8a0f020e0fcc01f801f00360142007c04f090e015485d800f148d00360e1806d001a01b4038804b0086016c026846c80b701b4005805a80db01c412b806d089e14ac61b406d80ce0062006c06d1ea20034038806380c6000401885cd01a23482036c073089601c4227804d92aa2b0c227802b0aca041c20a806d22021bfc026407388da355401780a11e5e1a8c026c47b009901c623d807104ae1fdc94981510b7a03fc026c107090e09d4026407183ea0004018847b020e121c01085cd009a1bfc00f858f00da113c763404d800200c40d4910d0f5e0d6c3c0804c808b011408f406d95c2003408240338ab200cc01c80d480d31f2c97d4045808a04a2026c04d110e015202cc65d105606fa007c00f00b1017e007825c80bb003c11c4057801e076202ac00f0369014e007816680a3003c4e0404f801e0582026c00f027d00fe0078136804300c40728274803b) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25827 : (runProg 6 (evenMask 217) (s25827,get4 s25827 0) p25827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h30 h56 h78 h92 h94 h102 h112 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u56 (R u22 (R u8 Z1217 8) 22) 56)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4100,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1040 u92 92),Z5224,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u107 Z1827 107),(R Z6554 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2845 56),(R Z7432 u24 24),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R Z190 u72 72),Z4556,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1267,Z5364,Z1267,Z1267⟩,⟨(R u56 (R u8 Z2059 8) 56),(R Z6825 u24 24),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨Z3077,(R Z7595 u92 92),Z3077,Z3077⟩⟩,⟨⟨Z501,Z4978,Z501,Z501⟩,⟨Z1422,Z5608,Z1422,Z1422⟩,⟨(R u109 Z2327 109),(R Z6959 u24 24),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u112 Z3300 112),Z7806,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5105 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1584,Z5861,Z1584,Z1584⟩,⟨(R u113 Z2613 113),(R Z7116 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4156 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1105 22),Z5255,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1873,(R Z6719 u24 24),Z1873,Z1873⟩,⟨Z2942,Z7481,Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z4664,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1309,Z5415,Z1309,Z1309⟩,⟨(R Z2202 u110 110),Z6872,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u109 Z3145 109),Z7629,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z554 107),Z5010,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1467 30),Z5660,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u49 Z2502 49),(R Z6978 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3357,Z7846,Z3357,Z3357⟩⟩,⟨⟨(R Z932 u86 86),(R Z5127 u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1604,Z6070,Z1604,Z1604⟩,⟨Z2670,Z7172,Z2670,Z2670⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4228,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1172 u24 24),Z5282,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u102 Z1972 102),Z6745,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2988,Z7518,Z2988,Z2988⟩⟩,⟨⟨(R Z350 u72 72),(R Z4915 u78 78),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1343,Z5532,Z1343,Z1343⟩,⟨(R u107 Z2233 107),Z6893,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7675 u24 24),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z5044,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u30 Z1520 30),Z5715,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u113 Z2520 113),Z7013,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3501⟩,⟨⟨Z980,(R Z5151 u78 78),Z980,Z980⟩,⟨Z1621,(R Z6302 u24 24),Z1621,Z1621⟩,⟨(R u113 Z2719 113),Z7246,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4462,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1189,Z5330,Z1189,Z1189⟩,⟨Z2017,Z6802,Z2017,Z2017⟩,⟨(R u107 Z3033 107),(R (R Z7568 u24 24) u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u65 Z443 65),Z4941,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1398,Z5558,Z1398,Z1398⟩,⟨(R u107 Z2272 107),Z6938,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3261 u111 111),(R Z7744 u92 92),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z767,(R Z5071 u78 78),Z767,Z767⟩,⟨(R u30 (R u22 Z1537 22) 30),Z5772,(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,⟨(R u113 Z2553 113),Z7036,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3582⟩,⟨⟨Z1005,(R Z5190 u78 78),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6426,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2807,Z7407,Z2807,Z2807⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4122 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1068,Z5229,Z1068,Z1068⟩,⟨Z1837,Z6618,Z1837,Z1837⟩,⟨(R u56 Z2857 56),(R Z7447 u92 92),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u1 Z206 1),Z4568,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1281,Z5375,Z1281,Z1281⟩,⟨(R u112 Z2080 112),(R Z6842 u92 92),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R Z3102 u92 92),Z7607,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z508 u78 78),Z4988,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1428,Z5615,Z1428,Z1428⟩,⟨(R u45 Z2339 45),Z6964,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u112 Z3309 112),Z7817,(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5112 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1588,(R Z5990 u92 92),Z1588,Z1588⟩,⟨Z2626,Z7152,Z2626,Z2626⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4168 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u22 Z1118 22) u24 24),Z5261,(R (R u22 Z1118 22) u24 24),(R (R u22 Z1118 22) u24 24)⟩,⟨Z1881,Z6725,Z1881,Z1881⟩,⟨Z2962,Z7485,Z2962,Z2962⟩⟩,⟨⟨(R u8 Z310 8),Z4692,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u30 Z1313 30),Z5511,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R Z2206 u110 110),Z6876,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3153,(R (R Z7644 u24 24) u92 92),Z3153,Z3153⟩⟩,⟨⟨Z559,Z5015,Z559,Z559⟩,⟨Z1503,Z5666,Z1503,Z1503⟩,⟨(R u113 Z2508 113),(R Z6993 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3412,Z7851,Z3412,Z3412⟩⟩,⟨⟨Z941,(R Z5135 u78 78),Z941,Z941⟩,⟨Z1608,Z6094,Z1608,Z1608⟩,⟨(R Z2677 u120 120),Z7209,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4252,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1177,Z5295,Z1177,Z1177⟩,⟨(R u102 Z1979 102),Z6779,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2993,Z7543,Z2993,Z2993⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4921,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5540,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2240 107),Z6898,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3220,(R Z7679 u24 24),Z3220,Z3220⟩⟩,⟨⟨(R u109 Z660 109),Z5055,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 (R u22 Z1524 22) 30),Z5732,(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u49 Z2525 49),Z7019,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3519⟩,⟨⟨Z985,(R Z5158 u78 78),Z985,Z985⟩,⟨(R u30 (R u16 Z1628 16) 30),Z6338,(R u30 (R u16 Z1628 16) 30),(R u30 (R u16 Z1628 16) 30)⟩,⟨Z2731,Z7272,Z2731,Z2731⟩,Z3860⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4488,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1196,Z5341,Z1196,Z1196⟩,⟨Z2029,Z6810,Z2029,Z2029⟩,⟨(R u107 Z3042 107),(R Z7573 u24 24),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z471,Z4946,Z471,Z471⟩,⟨(R Z1408 u92 92),Z5575,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2276 107),Z6943,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3265,(R Z7753 u92 92),Z3265,Z3265⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z5076 u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1572,Z5778,Z1572,Z1572⟩,⟨(R u113 Z2557 113),Z7078,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3599⟩,⟨⟨Z1019,Z5195,Z1019,Z1019⟩,⟨(R Z1756 u38 38),Z6442,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2830,(R Z7413 u92 92),Z2830,Z2830⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4138 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1090 u86 86),Z5237,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1849,Z6694,Z1849,Z1849⟩,⟨(R u56 (R Z2866 u24 24) 56),(R Z7452 u92 92),(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4584,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,Z5383,Z1287,Z1287⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6858,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u45 Z3108 45),Z7617,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z512,Z4993,Z512,Z512⟩,⟨Z1433,Z5623,Z1433,Z1433⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),Z6968,(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,⟨Z3319,Z7828,Z3319,Z3319⟩⟩,⟨⟨(R u22 Z894 22),(R Z5116 u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1592,Z6010,Z1592,Z1592⟩,⟨(R u56 Z2646 56),Z7161,(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4184 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1161,Z5267,Z1161,Z1161⟩,⟨Z1886,Z6729,Z1886,Z1886⟩,⟨Z2971,Z7495,Z2971,Z2971⟩⟩,⟨⟨Z342,(R Z4905 u78 78),Z342,Z342⟩,⟨(R u30 Z1319 30),Z5520,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u43 Z2222 43),Z6880,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u30 Z3176 30),(R (R Z7651 u24 24) u92 92),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z579,Z5022,Z579,Z579⟩,⟨Z1509,Z5695,Z1509,Z1509⟩,⟨(R u113 Z2512 113),(R Z6997 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3432⟩,⟨⟨Z960,(R Z5139 u78 78),Z960,Z960⟩,⟨Z1612,Z6138,Z1612,Z1612⟩,⟨(R u49 Z2682 49),(R Z7217 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4384,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,Z5301,Z1181,Z1181⟩,⟨(R u102 Z1988 102),Z6787,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2997,Z7553,Z2997,Z2997⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4928,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1360,Z5545,Z1360,Z1360⟩,⟨(R u43 Z2245 43),Z6912,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3236,(R Z7684 u24 24),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z682 16),(R Z5060 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u30 (R u22 Z1528 22) 30),Z5750,(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,⟨(R u49 Z2529 49),Z7023,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3540⟩,⟨⟨Z991,(R Z5164 u78 78),Z991,Z991⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R Z6362 u92 92),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u102 Z2777 102),Z7289,(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3864⟩⟩,⟨⟨⟨Z175,Z4514,Z175,Z175⟩,⟨Z1232,Z5346,Z1232,Z1232⟩,⟨(R Z2043 u111 111),Z6814,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z3052,(R Z7578 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z480,Z4967,Z480,Z480⟩,⟨Z1412,Z5588,Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z6951,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u56 Z3273 56),(R Z7762 u92 92),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z5081 u78 78),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1576,Z5800,Z1576,Z1576⟩,⟨(R u49 Z2576 49),(R Z7095 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3620⟩,⟨⟨Z1027,Z5199,Z1027,Z1027⟩,⟨(R u102 Z1774 102),(R Z6466 u24 24),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R Z2834 u120 120),Z7419,(R Z2834 u120 120),(R Z2834 u120 120)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4148 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 (R u22 Z1100 22) 30),Z5245,(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1862,Z6714,Z1862,Z1862⟩,⟨(R u113 Z2924 113),Z7474,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4600,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1305,Z5400,Z1305,Z1305⟩,⟨Z2175,Z6866,Z2175,Z2175⟩,⟨(R u109 Z3137 109),Z7625,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z545 107),Z5002,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1437,Z5650,Z1437,Z1437⟩,⟨(R u49 Z2490 49),(R Z6974 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3326,Z7836,Z3326,Z3326⟩⟩,⟨⟨Z925,(R Z5121 u78 78),Z925,Z925⟩,⟨Z1600,Z6042,Z1600,Z1600⟩,⟨Z2662,Z7166,Z2662,Z2662⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4212,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1165,Z5274,Z1165,Z1165⟩,⟨Z1890,Z6740,Z1890,Z1890⟩,⟨Z2979,Z7500,Z2979,Z2979⟩⟩,⟨⟨Z346,(R Z4910 u78 78),Z346,Z346⟩,⟨(R u30 Z1325 30),Z5525,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u107 Z2228 107),Z6887,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3189,(R Z7669 u24 24),Z3189,Z3189⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5028,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1515 u94 94),Z5708,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2516 113),Z7009,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3493⟩,⟨⟨Z969,(R Z5146 u78 78),Z969,Z969⟩,⟨Z1616,(R Z6194 u92 92),Z1616,Z1616⟩,⟨(R u113 Z2712 113),(R Z7233 u24 24),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4426,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1185,Z5312,Z1185,Z1185⟩,⟨(R (R u102 Z1994 102) u110 110),(R Z6794 u24 24),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R u43 Z3009 43),Z7561,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u1 Z414 1),Z4936,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1371,Z5552,Z1371,Z1371⟩,⟨(R u43 Z2252 43),Z6933,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3246,(R Z7695 u92 92),Z3246,Z3246⟩⟩,⟨⟨Z724,(R Z5064 u78 78),Z724,Z724⟩,⟨(R u30 Z1532 30),Z5759,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u113 Z2549 113),Z7030,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3557⟩,⟨⟨Z998,(R Z5177 u78 78),Z998,Z998⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z6406,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u56 Z2791 56),(R Z7399 u24 24),(R u56 Z2791 56),(R u56 Z2791 56)⟩,Z3874⟩⟩,⟨⟨⟨Z183,Z4544,Z183,Z183⟩,⟨(R (R Z1252 u72 72) u120 120),Z5353,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2048 u111 111),(R (R Z6819 u24 24) u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z3070,(R Z7591 u92 92),Z3070,Z3070⟩⟩,⟨⟨Z488,Z4972,Z488,Z488⟩,⟨Z1417,Z5597,Z1417,Z1417⟩,⟨(R u109 Z2323 109),Z6955,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u56 Z3282 56),Z7799,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨(R u16 Z789 16),(R Z5087 u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1580,Z5816,Z1580,Z1580⟩,⟨(R u113 Z2603 113),Z7104,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3641⟩,⟨⟨(R Z1036 u92 92),Z5206,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u43 Z1789 43),(R Z6486 u24 24),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2838 u120 120),(R Z7427 u24 24),(R Z2838 u120 120),(R Z2838 u120 120)⟩,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4112,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1041 u92 92),Z5225,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u107 Z1828 107),(R Z6558 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2846 56),(R Z7433 u24 24),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z192 u72 72),Z4563,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1275,Z5370,Z1275,Z1275⟩,⟨(R u56 (R u8 Z2068 8) 56),(R Z6826 u24 24),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨Z3089,(R Z7596 u92 92),Z3089,Z3089⟩⟩,⟨⟨Z505,Z4980,Z505,Z505⟩,⟨Z1423,Z5610,Z1423,Z1423⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6960,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R u112 Z3302 112),Z7808,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5106 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1585,Z5962,Z1585,Z1585⟩,⟨(R u113 Z2614 113),(R Z7117 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4162 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 (R u22 Z1112 22) 30),Z5256,(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z1876,(R Z6721 u92 92),Z1876,Z1876⟩,⟨Z2946,Z7482,Z2946,Z2946⟩⟩,⟨⟨Z300,Z4668,Z300,Z300⟩,⟨Z1310,Z5416,Z1310,Z1310⟩,⟨(R Z2203 u110 110),Z6873,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u109 Z3147 109),Z7632,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u107 Z556 107),Z5011,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1468 30),Z5662,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u49 Z2505 49),(R Z6979 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,Z7847,Z3359,Z3359⟩⟩,⟨⟨Z933,(R Z5128 u78 78),Z933,Z933⟩,⟨Z1605,Z6074,Z1605,Z1605⟩,⟨Z2674,Z7191,Z2674,Z2674⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4232,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1173 u24 24),Z5283,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u102 Z1973 102),Z6751,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2990,(R Z7525 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R Z351 u72 72),(R Z4918 u78 78),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1353,Z5533,Z1353,Z1353⟩,⟨(R u107 Z2234 107),Z6894,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7676 u24 24),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z5045,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u30 (R u22 Z1521 22) 30),Z5716,(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u113 Z2521 113),Z7014,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3503⟩,⟨⟨Z982,(R Z5154 u78 78),Z982,Z982⟩,⟨Z1623,Z6318,Z1623,Z1623⟩,⟨(R u113 Z2720 113),(R Z7253 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4472,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,Z5331,Z1190,Z1190⟩,⟨Z2020,(R Z6806 u24 24),Z2020,Z2020⟩,⟨(R u107 Z3035 107),(R Z7570 u24 24),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u65 Z449 65),Z4942,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,Z5569,Z1400,Z1400⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6940,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨(R Z3262 u111 111),(R Z7745 u92 92),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z5072 u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u30 Z1538 30),Z5773,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u113 Z2554 113),(R Z7041 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3585⟩,⟨⟨Z1009,(R Z5191 u78 78),Z1009,Z1009⟩,⟨Z1731,Z6430,Z1731,Z1731⟩,⟨Z2827,Z7408,Z2827,Z2827⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4124 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,Z5232,Z1082,Z1082⟩,⟨Z1840,Z6638,Z1840,Z1840⟩,⟨(R u56 (R Z2863 u24 24) 56),(R Z7448 u92 92),(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4578,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1283,Z5379,Z1283,Z1283⟩,⟨(R u112 (R u102 Z2086 102) 112),(R Z6843 u92 92),(R u112 (R u102 Z2086 102) 112),(R u112 (R u102 Z2086 102) 112)⟩,⟨(R Z3103 u92 92),Z7608,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z509,Z4989,Z509,Z509⟩,⟨Z1429,Z5616,Z1429,Z1429⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6965,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3312 u120 120),Z7819,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5113 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1589,Z5998,Z1589,Z1589⟩,⟨Z2628,Z7158,Z2628,Z2628⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4178 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,Z5262,Z1148,Z1148⟩,⟨Z1882,Z6726,Z1882,Z1882⟩,⟨Z2965,Z7488,Z2965,Z2965⟩⟩,⟨⟨Z320,Z4724,Z320,Z320⟩,⟨(R u30 Z1314 30),Z5512,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u43 Z2211 43),Z6877,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3158,(R (R Z7647 u24 24) u92 92),Z3158,Z3158⟩⟩,⟨⟨Z565,Z5018,Z565,Z565⟩,⟨Z1504,Z5669,Z1504,Z1504⟩,⟨(R u113 Z2509 113),(R Z6994 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3413,Z7852,Z3413,Z3413⟩⟩,⟨⟨Z957,(R Z5136 u78 78),Z957,Z957⟩,⟨Z1609,Z6098,Z1609,Z1609⟩,⟨(R Z2679 u120 120),Z7210,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4274,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1178,Z5296,Z1178,Z1178⟩,⟨(R u102 Z1981 102),Z6780,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2994,Z7546,Z2994,Z2994⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4923,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R Z1357 u92 92),Z5541,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6900,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3232,(R Z7681 u24 24),Z3232,Z3232⟩⟩,⟨⟨(R u109 Z663 109),Z5056,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1525 30),Z5740,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u49 Z2526 49),Z7020,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3521⟩,⟨⟨Z986,(R Z5159 u78 78),Z986,Z986⟩,⟨(R u16 Z1631 16),Z6346,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2734,Z7278,Z2734,Z2734⟩,Z3861⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4492,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1197,Z5342,Z1197,Z1197⟩,⟨Z2032,Z6811,Z2032,Z2032⟩,⟨(R u107 Z3044 107),(R Z7574 u24 24),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z472,Z4949,Z472,Z472⟩,⟨(R Z1409 u92 92),Z5584,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2277 107),Z6945,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u56 Z3266 56),(R Z7754 u92 92),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R Z776 u111 111),(R Z5077 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1573,Z5786,Z1573,Z1573⟩,⟨(R u113 Z2558 113),Z7079,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3609⟩,⟨⟨Z1021,Z5196,Z1021,Z1021⟩,⟨(R u102 Z1768 102),Z6446,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2831,Z7415,Z2831,Z2831⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4142 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1091 u86 86),Z5238,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1850,Z6698,Z1850,Z1850⟩,⟨Z2893,Z7462,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z231 65),Z4586,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1301,Z5387,Z1301,Z1301⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6859,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u45 Z3115 45),Z7618,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u43 Z522 43),Z4995,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1434,Z5624,Z1434,Z1434⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z6970,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,⟨Z3320,Z7829,Z3320,Z3320⟩⟩,⟨⟨Z907,(R Z5117 u78 78),Z907,Z907⟩,⟨Z1593,Z6014,Z1593,Z1593⟩,⟨(R u56 Z2647 56),Z7163,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4186 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1162,Z5268,Z1162,Z1162⟩,⟨Z1887,Z6730,Z1887,Z1887⟩,⟨Z2972,Z7496,Z2972,Z2972⟩⟩,⟨⟨Z343,(R Z4907 u78 78),Z343,Z343⟩,⟨(R u30 Z1320 30),Z5521,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u43 Z2223 43),Z6882,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3179,(R Z7661 u24 24),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z582 16),Z5023,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1510,Z5697,Z1510,Z1510⟩,⟨(R u113 Z2513 113),(R Z6998 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3439⟩,⟨⟨Z962,(R Z5141 u78 78),Z962,Z962⟩,⟨Z1613,Z6158,Z1613,Z1613⟩,⟨(R u49 Z2688 49),Z7220,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4386,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1182,Z5302,Z1182,Z1182⟩,⟨(R (R u102 Z1990 102) u110 110),Z6788,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2998,Z7555,Z2998,Z2998⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4930,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1361,Z5548,Z1361,Z1361⟩,⟨(R u43 Z2246 43),Z6915,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3239,(R Z7685 u24 24),Z3239,Z3239⟩⟩,⟨⟨(R u30 (R u16 Z683 16) 30),(R Z5061 u78 78),(R u30 (R u16 Z683 16) 30),(R u30 (R u16 Z683 16) 30)⟩,⟨(R u30 Z1529 30),Z5754,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u49 Z2530 49),Z7027,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3543⟩,⟨⟨Z992,(R Z5172 u78 78),Z992,Z992⟩,⟨(R (R Z1673 u92 92) u94 94),Z6382,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R (R Z2782 u86 86) u120 120),Z7291,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,Z3866⟩⟩,⟨⟨⟨Z176,Z4516,Z176,Z176⟩,⟨(R (R Z1249 u86 86) u120 120),Z5349,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R Z2044 u111 111),Z6815,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z3063,Z7586,Z3063,Z3063⟩⟩,⟨⟨Z483,Z4968,Z483,Z483⟩,⟨Z1414,Z5589,Z1414,Z1414⟩,⟨(R u45 Z2307 45),Z6952,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u56 Z3275 56),(R Z7765 u92 92),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R u16 Z783 16),(R Z5082 u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1577,Z5804,Z1577,Z1577⟩,⟨(R u49 Z2579 49),(R Z7097 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3632⟩,⟨⟨Z1028,Z5201,Z1028,Z1028⟩,⟨(R u102 Z1775 102),(R Z6470 u24 24),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R Z2835 u120 120),Z7420,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4150 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1101 22),Z5247,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1863,Z6716,Z1863,Z1863⟩,⟨(R u113 Z2928 113),Z7475,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z244,Z4616,Z244,Z244⟩,⟨Z1306,Z5401,Z1306,Z1306⟩,⟨Z2176,Z6869,Z2176,Z2176⟩,⟨(R u109 Z3139 109),Z7626,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u107 Z547 107),Z5003,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1438,Z5651,Z1438,Z1438⟩,⟨(R u49 Z2495 49),(R Z6975 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3337,Z7837,Z3337,Z3337⟩⟩,⟨⟨Z929,(R Z5124 u78 78),Z929,Z929⟩,⟨Z1601,Z6050,Z1601,Z1601⟩,⟨Z2663,Z7167,Z2663,Z2663⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4214,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1166,Z5275,Z1166,Z1166⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6742,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2982,(R (R Z7502 u24 24) u92 92),Z2982,Z2982⟩⟩,⟨⟨(R Z347 u72 72),(R Z4911 u78 78),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u30 Z1326 30),Z5529,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u107 Z2229 107),Z6888,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3195,(R Z7672 u24 24),Z3195,Z3195⟩⟩,⟨⟨(R Z613 u80 80),Z5036,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1516 u94 94),Z5710,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2517 113),Z7010,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3495⟩,⟨⟨Z970,(R Z5147 u78 78),Z970,Z970⟩,⟨Z1617,Z6210,Z1617,Z1617⟩,⟨(R u113 Z2713 113),(R Z7234 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4428,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1186,Z5327,Z1186,Z1186⟩,⟨(R (R u102 Z1995 102) u110 110),(R Z6796 u92 92),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R u43 Z3018 43),Z7563,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z434 65),Z4938,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,Z5553,Z1383,Z1383⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6934 u24 24),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3252,Z7709,Z3252,Z3252⟩⟩,⟨⟨(R u16 Z732 16),(R Z5066 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u30 (R u22 Z1534 22) 30),Z5760,(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,⟨(R u113 Z2550 113),Z7031,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3575⟩,⟨⟨Z999,(R Z5180 u78 78),Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6410 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u56 Z2795 56),(R Z7401 u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3875⟩⟩,⟨⟨⟨Z187,Z4548,Z187,Z187⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),Z5357,(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨Z2049,(R Z6821 u24 24),Z2049,Z2049⟩,⟨Z3073,(R Z7592 u92 92),Z3073,Z3073⟩⟩,⟨⟨Z489,Z4973,Z489,Z489⟩,⟨Z1418,Z5598,Z1418,Z1418⟩,⟨(R u109 Z2324 109),Z6956,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u112 Z3293 112),Z7803,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z5102 u78 78),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1581,Z5840,Z1581,Z1581⟩,⟨(R u113 Z2604 113),(R Z7111 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3652⟩,⟨⟨(R Z1037 u92 92),Z5207,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1815 107),Z6518,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2841 56),(R Z7428 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4116,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1042,Z5226,Z1042,Z1042⟩,⟨(R u107 Z1830 107),(R Z6562 u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u56 Z2851 56),(R Z7434 u92 92),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z193 u72 72),Z4564,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1276,Z5372,Z1276,Z1276⟩,⟨(R u102 Z2076 102),(R Z6828 u24 24),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R Z3100 u92 92),Z7605,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z506 u78 78),Z4981,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1425,Z5611,Z1425,Z1425⟩,⟨(R u45 Z2335 45),(R Z6961 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3303,Z7810,Z3303,Z3303⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5108 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1586,Z5974,Z1586,Z1586⟩,⟨(R u113 Z2616 113),(R Z7133 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4164 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 (R u22 Z1113 22) 30),Z5257,(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z1879,Z6723,Z1879,Z1879⟩,⟨Z2958,Z7483,Z2958,Z2958⟩⟩,⟨⟨(R u8 Z308 8),Z4672,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1311,Z5417,Z1311,Z1311⟩,⟨(R Z2204 u110 110),Z6874,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u109 Z3150 109),(R Z7637 u24 24),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u107 Z557 107),Z5012,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1471 30),Z5663,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u113 Z2506 113),(R Z6980 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3392,Z7848,Z3392,Z3392⟩⟩,⟨⟨(R Z934 u86 86),(R Z5129 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1606,Z6082,Z1606,Z1606⟩,⟨(R Z2675 u120 120),(R Z7192 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4244,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1175,Z5284,Z1175,Z1175⟩,⟨(R u102 Z1975 102),Z6758,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2991,(R Z7526 u92 92),Z2991,Z2991⟩⟩,⟨⟨Z352,(R Z4919 u78 78),Z352,Z352⟩,⟨(R (R Z1354 u92 92) u94 94),Z5536,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2238 107),Z6896,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3210 u94 94) u110 110),(R Z7677 u24 24),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨(R u109 Z657 109),Z5046,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1522 30),Z5719,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2522,Z7016,Z2522,Z2522⟩,Z3506⟩,⟨⟨Z983,(R Z5155 u78 78),Z983,Z983⟩,⟨Z1625,Z6330,Z1625,Z1625⟩,⟨(R u113 Z2725 113),(R Z7255 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3858⟩⟩,⟨⟨⟨Z139,Z4474,Z139,Z139⟩,⟨Z1193,Z5339,Z1193,Z1193⟩,⟨Z2021,Z6807,Z2021,Z2021⟩,⟨(R u107 Z3037 107),(R Z7571 u24 24),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z455,Z4943,Z455,Z455⟩,⟨Z1401,Z5570,Z1401,Z1401⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6941,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨(R Z3263 u111 111),(R Z7748 u92 92),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z5074 u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u30 (R u22 Z1539 22) 30),Z5776,(R u30 (R u22 Z1539 22) 30),(R u30 (R u22 Z1539 22) 30)⟩,⟨(R u113 Z2555 113),Z7069,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3586⟩,⟨⟨Z1016,(R Z5192 u78 78),Z1016,Z1016⟩,⟨(R Z1754 u38 38),Z6434,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2828,(R Z7411 u24 24),Z2828,Z2828⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4126 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1083,Z5233,Z1083,Z1083⟩,⟨Z1841,Z6674,Z1841,Z1841⟩,⟨(R u56 (R Z2864 u24 24) 56),(R Z7449 u92 92),(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨(R u65 Z225 65),Z4580,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1284,Z5380,Z1284,Z1284⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6844 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3104 u92 92),Z7612,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R Z510 u78 78),Z4990,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1431,Z5618,Z1431,Z1431⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6966,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3317,Z7825,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5114 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1590,Z6002,Z1590,Z1590⟩,⟨(R u56 Z2634 56),Z7159,(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4180 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1159,Z5265,Z1159,Z1159⟩,⟨Z1884,Z6727,Z1884,Z1884⟩,⟨Z2968,Z7490,Z2968,Z2968⟩⟩,⟨⟨Z340,Z4732,Z340,Z340⟩,⟨Z1317,Z5518,Z1317,Z1317⟩,⟨(R u43 Z2213 43),Z6878,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u30 Z3171 30),(R (R Z7648 u24 24) u92 92),(R u30 Z3171 30),(R u30 Z3171 30)⟩⟩,⟨⟨(R u16 Z576 16),Z5019,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1506,Z5670,Z1506,Z1506⟩,⟨(R u113 Z2510 113),(R Z6995 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3417⟩,⟨⟨Z958,(R Z5137 u78 78),Z958,Z958⟩,⟨Z1610,Z6118,Z1610,Z1610⟩,⟨(R Z2680 u120 120),(R Z7215 u24 24),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3823⟩⟩,⟨⟨⟨Z88,Z4370,Z88,Z88⟩,⟨Z1179,Z5297,Z1179,Z1179⟩,⟨(R u102 Z1982 102),(R Z6781 u24 24),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2995,Z7547,Z2995,Z2995⟩⟩,⟨⟨(R u8 Z360 8),Z4924,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1358 u94 94),Z5542,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2242,(R Z6905 u24 24),Z2242,Z2242⟩,⟨Z3234,(R Z7682 u24 24),Z3234,Z3234⟩⟩,⟨⟨(R u109 Z664 109),(R Z5057 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1526 30),Z5741,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u49 Z2527 49),Z7021,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3522⟩,⟨⟨Z988,(R Z5162 u78 78),Z988,Z988⟩,⟨(R u30 (R u16 Z1637 16) 30),Z6350,(R u30 (R u16 Z1637 16) 30),(R u30 (R u16 Z1637 16) 30)⟩,⟨(R u56 (R u22 Z2749 22) 56),Z7286,(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩,Z3862⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4508,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1199,Z5343,Z1199,Z1199⟩,⟨Z2035,Z6812,Z2035,Z2035⟩,⟨(R u107 Z3045 107),(R Z7576 u24 24),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z475,Z4950,Z475,Z475⟩,⟨(R Z1410 u92 92),Z5585,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2278 107),Z6946,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u56 Z3269 56),(R Z7755 u92 92),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R u16 Z778 16),(R Z5078 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1574,Z5787,Z1574,Z1574⟩,⟨Z2574,Z7082,Z2574,Z2574⟩,Z3610⟩,⟨⟨Z1022,Z5197,Z1022,Z1022⟩,⟨(R u102 Z1769 102),(R Z6450 u24 24),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2832,Z7417,Z2832,Z2832⟩,(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4144 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1093 u86 86),Z5241,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1853,Z6705,Z1853,Z1853⟩,⟨(R u49 Z2902 49),Z7464,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4588,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1302,Z5388,Z1302,Z1302⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6860,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u45 Z3121 45),Z7619,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u43 Z531 43),Z4996,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1435,Z5636,Z1435,Z1435⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R Z6971 u24 24),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,⟨Z3322,Z7833,Z3322,Z3322⟩⟩,⟨⟨Z923,(R Z5118 u78 78),Z923,Z923⟩,⟨Z1594,Z6022,Z1594,Z1594⟩,⟨Z2648,Z7164,Z2648,Z2648⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4188 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1163,Z5270,Z1163,Z1163⟩,⟨Z1888,Z6735,Z1888,Z1888⟩,⟨Z2973,Z7497,Z2973,Z2973⟩⟩,⟨⟨Z344,(R Z4908 u78 78),Z344,Z344⟩,⟨Z1323,Z5522,Z1323,Z1323⟩,⟨(R u43 Z2225 43),Z6883,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3185,(R Z7666 u24 24),Z3185,Z3185⟩⟩,⟨⟨Z589,Z5026,Z589,Z589⟩,⟨(R Z1513 u94 94),Z5705,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2514 113),(R Z6999 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3488⟩,⟨⟨Z967,(R Z5142 u78 78),Z967,Z967⟩,⟨Z1614,Z6182,Z1614,Z1614⟩,⟨(R u49 Z2694 49),Z7225,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4388,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1183,Z5310,Z1183,Z1183⟩,⟨(R (R u102 Z1991 102) u110 110),Z6789,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2999,Z7557,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4931,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1362,Z5549,Z1362,Z1362⟩,⟨(R u43 Z2250 43),Z6916,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3241,(R Z7687 u24 24),Z3241,Z3241⟩⟩,⟨⟨(R u30 (R u16 Z685 16) 30),(R Z5062 u78 78),(R u30 (R u16 Z685 16) 30),(R u30 (R u16 Z685 16) 30)⟩,⟨(R u30 (R u22 Z1530 22) 30),Z5755,(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u49 Z2531 49),Z7028,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3553⟩,⟨⟨Z993,(R Z5175 u78 78),Z993,Z993⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z6390,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨Z2787,Z7292,Z2787,Z2787⟩,Z3868⟩⟩,⟨⟨⟨Z177,Z4528,Z177,Z177⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),Z5350,(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R Z2046 u111 111),Z6816,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z3065,(R Z7589 u92 92),Z3065,Z3065⟩⟩,⟨⟨Z484,Z4969,Z484,Z484⟩,⟨Z1415,Z5591,Z1415,Z1415⟩,⟨(R u45 Z2309 45),Z6953,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3277,(R Z7768 u92 92),Z3277,Z3277⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z5085 u78 78),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1578,Z5814,Z1578,Z1578⟩,⟨(R u49 Z2588 49),Z7102,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3633⟩,⟨⟨Z1031,Z5202,Z1031,Z1031⟩,⟨Z1781,(R Z6474 u24 24),Z1781,Z1781⟩,⟨(R Z2836 u120 120),Z7422,(R Z2836 u120 120),(R Z2836 u120 120)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4152 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u30 (R u22 Z1103 22) 30),Z5248,(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z1869,Z6717,Z1869,Z1869⟩,⟨(R u113 Z2934 113),Z7476,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z247,Z4620,Z247,Z247⟩,⟨Z1307,Z5402,Z1307,Z1307⟩,⟨Z2178,Z6870,Z2178,Z2178⟩,⟨(R u109 Z3141 109),Z7627,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u107 Z548 107),Z5006,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1439,Z5652,Z1439,Z1439⟩,⟨(R u49 Z2496 49),(R Z6976 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3339,Z7844,Z3339,Z3339⟩⟩,⟨⟨(R Z930 u86 86),(R Z5125 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1602,(R Z6054 u24 24),Z1602,Z1602⟩,⟨Z2664,Z7170,Z2664,Z2664⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4216,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,Z5276,Z1167,Z1167⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6743,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2985,(R Z7507 u24 24),Z2985,Z2985⟩⟩,⟨⟨(R Z348 u72 72),(R Z4912 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1341,Z5530,Z1341,Z1341⟩,⟨(R u107 Z2230 107),(R Z6889 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3205 u110 110),(R Z7673 u24 24),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z5040,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1517 u94 94),Z5711,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2518 113),Z7011,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3498⟩,⟨⟨Z971,(R Z5148 u78 78),Z971,Z971⟩,⟨Z1618,Z6218,Z1618,Z1618⟩,⟨(R u113 Z2714 113),(R Z7238 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4430,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1187,Z5328,Z1187,Z1187⟩,⟨Z1996,Z6800,Z1996,Z1996⟩,⟨(R u107 Z3028 107),Z7564,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u65 Z437 65),Z4939,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1385,Z5556,Z1385,Z1385⟩,⟨(R u107 Z2270 107),Z6935,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3258 u111 111),Z7728,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z761,(R Z5067 u78 78),Z761,Z761⟩,⟨(R u30 Z1535 30),Z5768,(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u113 Z2551 113),Z7032,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3579⟩,⟨⟨Z1003,(R Z5181 u78 78),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6418,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u56 Z2796 56),Z7405,(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3878⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4552,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1254,Z5361,Z1254,Z1254⟩,⟨(R u56 Z2055 56),(R Z6823 u24 24),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z3075,(R Z7593 u92 92),Z3075,Z3075⟩⟩,⟨⟨Z499,Z4976,Z499,Z499⟩,⟨Z1419,Z5605,Z1419,Z1419⟩,⟨(R u109 Z2325 109),Z6957,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3294,Z7804,Z3294,Z3294⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z5103 u78 78),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1582,Z5852,Z1582,Z1582⟩,⟨(R u113 Z2605 113),(R Z7114 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3654⟩,⟨⟨Z1038,Z5222,Z1038,Z1038⟩,⟨(R u107 Z1818 107),(R Z6542 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2842 56),(R Z7429 u24 24),(R u56 Z2842 56),(R u56 Z2842 56)⟩,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4120,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1044 22),Z5228,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1833,Z6610,Z1833,Z1833⟩,⟨(R u56 Z2852 56),Z7442,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z194,Z4566,Z194,Z194⟩,⟨Z1278,Z5373,Z1278,Z1278⟩,⟨(R u112 (R u102 Z2077 102) 112),Z6833,(R u112 (R u102 Z2077 102) 112),(R u112 (R u102 Z2077 102) 112)⟩,⟨(R Z3101 u92 92),Z7606,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z507 u78 78),Z4982,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1426,Z5614,Z1426,Z1426⟩,⟨(R u45 Z2336 45),Z6963,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u112 Z3306 112),Z7815,(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5109 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1587,Z5978,Z1587,Z1587⟩,⟨(R u113 Z2617 113),Z7149,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3684⟩⟩,⟨⟨⟨Z35,(R Z4166 u78 78),Z35,Z35⟩,⟨(R u30 (R u22 Z1115 22) 30),Z5258,(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z1880,Z6724,Z1880,Z1880⟩,⟨Z2959,Z7484,Z2959,Z2959⟩⟩,⟨⟨(R u8 Z309 8),Z4688,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u30 Z1312 30),Z5510,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2205,Z6875,Z2205,Z2205⟩,⟨(R u109 Z3151 109),(R Z7639 u24 24),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u107 Z558 107),Z5014,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1477,Z5665,Z1477,Z1477⟩,⟨(R u113 Z2507 113),(R Z6981 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3399,Z7849,Z3399,Z3399⟩⟩,⟨⟨Z936,(R Z5132 u78 78),Z936,Z936⟩,⟨Z1607,Z6086,Z1607,Z1607⟩,⟨(R Z2676 u120 120),Z7200,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1176,Z5292,Z1176,Z1176⟩,⟨(R u102 Z1976 102),Z6760,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2992,(R Z7527 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u8 Z354 8),(R Z4920 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5539,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2239 107),Z6897,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3211,(R Z7678 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u109 Z659 109),Z5054,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1523 30),Z5722,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u49 Z2524 49),Z7018,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3517⟩,⟨⟨Z984,(R Z5156 u78 78),Z984,Z984⟩,⟨(R u30 Z1626 30),Z6334,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2726 113),(R Z7256 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3859⟩⟩,⟨⟨⟨Z141,Z4476,Z141,Z141⟩,⟨Z1194,Z5340,Z1194,Z1194⟩,⟨Z2026,(R Z6808 u92 92),Z2026,Z2026⟩,⟨(R u107 Z3041 107),(R Z7572 u24 24),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z459,Z4945,Z459,Z459⟩,⟨(R Z1407 u92 92),Z5571,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6942,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3264,(R Z7750 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z5075 u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u30 Z1542 30),Z5777,(R u30 Z1542 30),(R u30 Z1542 30)⟩,⟨(R u113 Z2556 113),Z7076,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3598⟩,⟨⟨Z1018,Z5194,Z1018,Z1018⟩,⟨Z1755,Z6438,Z1755,Z1755⟩,⟨Z2829,Z7412,Z2829,Z2829⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4128 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1089 u86 86),Z5236,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1847,Z6685,Z1847,Z1847⟩,⟨(R u56 (R Z2865 u24 24) 56),(R Z7451 u92 92),(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4582,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1286,Z5381,Z1286,Z1286⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6857,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3105,Z7616,Z3105,Z3105⟩⟩,⟨⟨(R Z511 u78 78),Z4992,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1432,Z5622,Z1432,Z1432⟩,⟨(R u112 Z2478 112),Z6967,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3318,Z7827,Z3318,Z3318⟩⟩,⟨⟨Z883,(R Z5115 u78 78),Z883,Z883⟩,⟨Z1591,Z6006,Z1591,Z1591⟩,⟨(R u56 Z2645 56),Z7160,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4182 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1160,Z5266,Z1160,Z1160⟩,⟨Z1885,Z6728,Z1885,Z1885⟩,⟨Z2970,(R Z7491 u92 92),Z2970,Z2970⟩⟩,⟨⟨Z341,(R Z4904 u78 78),Z341,Z341⟩,⟨(R u30 Z1318 30),Z5519,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u43 Z2214 43),Z6879,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u30 Z3173 30),(R (R Z7649 u24 24) u92 92),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u16 Z577 16),Z5020,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1507,Z5671,Z1507,Z1507⟩,⟨(R u113 Z2511 113),(R Z6996 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3418⟩,⟨⟨Z959,(R Z5138 u78 78),Z959,Z959⟩,⟨Z1611,(R Z6122 u24 24),Z1611,Z1611⟩,⟨Z2681,Z7216,Z2681,Z2681⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4383,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1180,Z5300,Z1180,Z1180⟩,⟨(R u102 Z1985 102),(R Z6783 u92 92),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2996,Z7552,Z2996,Z2996⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4927,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5544,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2244 43),(R Z6907 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3235,(R Z7683 u24 24),Z3235,Z3235⟩⟩,⟨⟨(R Z665 u78 78),(R Z5059 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 (R u22 Z1527 22) 30),Z5742,(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨(R u49 Z2528 49),Z7022,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3528⟩,⟨⟨Z989,(R Z5163 u78 78),Z989,Z989⟩,⟨Z1660,(R Z6354 u24 24),Z1660,Z1660⟩,⟨(R u102 Z2768 102),Z7288,(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3863⟩⟩,⟨⟨⟨Z165,Z4512,Z165,Z165⟩,⟨Z1200,Z5345,Z1200,Z1200⟩,⟨Z2041,Z6813,Z2041,Z2041⟩,⟨Z3047,(R Z7577 u24 24),Z3047,Z3047⟩⟩,⟨⟨Z478,Z4951,Z478,Z478⟩,⟨(R Z1411 u92 92),Z5586,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2297 45),(R Z6949 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3271,(R Z7759 u92 92),Z3271,Z3271⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z5079 u78 78),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1575,Z5788,Z1575,Z1575⟩,⟨Z2575,Z7091,Z2575,Z2575⟩,Z3613⟩,⟨⟨Z1025,Z5198,Z1025,Z1025⟩,⟨(R u102 Z1770 102),(R (R Z6454 u24 24) u92 92),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2833,Z7418,Z2833,Z2833⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4146 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1094,Z5244,Z1094,Z1094⟩,⟨Z1858,Z6713,Z1858,Z1858⟩,⟨(R u113 Z2921 113),Z7468,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4596,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1304,Z5389,Z1304,Z1304⟩,⟨Z2155,Z6863,Z2155,Z2155⟩,⟨(R u109 Z3134 109),Z7623,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 Z542 107),Z5001,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1436,Z5637,Z1436,Z1436⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R (R Z6972 u24 24) u92 92),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,⟨Z3324,Z7834,Z3324,Z3324⟩⟩,⟨⟨Z924,(R Z5120 u78 78),Z924,Z924⟩,⟨Z1599,Z6034,Z1599,Z1599⟩,⟨Z2652,Z7165,Z2652,Z2652⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4202,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1164,Z5271,Z1164,Z1164⟩,⟨Z1889,(R Z6736 u24 24),Z1889,Z1889⟩,⟨Z2976,Z7498,Z2976,Z2976⟩⟩,⟨⟨Z345,(R Z4909 u78 78),Z345,Z345⟩,⟨(R u30 Z1324 30),Z5523,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2226 107),Z6886,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3186,(R Z7667 u24 24),Z3186,Z3186⟩⟩,⟨⟨Z593,Z5027,Z593,Z593⟩,⟨(R Z1514 u94 94),Z5707,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2515 113),(R Z7000 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3489⟩,⟨⟨Z968,(R Z5145 u78 78),Z968,Z968⟩,⟨Z1615,(R Z6186 u24 24),Z1615,Z1615⟩,⟨(R u113 Z2708 113),(R Z7232 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4416,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1184,Z5311,Z1184,Z1184⟩,⟨(R (R u102 Z1993 102) u110 110),Z6793,(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R u43 Z3005 43),Z7559,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4935,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1365,Z5550,Z1365,Z1365⟩,⟨(R u43 Z2251 43),Z6932,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3242,(R Z7693 u92 92),Z3242,Z3242⟩⟩,⟨⟨(R u30 Z688 30),(R Z5063 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1531 30),Z5758,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u49 Z2532 49),Z7029,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3555⟩,⟨⟨Z997,(R Z5176 u78 78),Z997,Z997⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z6402 u24 24),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u56 Z2790 56),Z7398,(R u56 Z2790 56),(R u56 Z2790 56)⟩,Z3873⟩⟩,⟨⟨⟨Z181,Z4532,Z181,Z181⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),Z5351,(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R Z2047 u111 111),Z6817,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3067,(R Z7590 u92 92),Z3067,Z3067⟩⟩,⟨⟨Z485,Z4970,Z485,Z485⟩,⟨Z1416,Z5595,Z1416,Z1416⟩,⟨(R u109 Z2322 109),Z6954,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u56 Z3279 56),Z7797,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z5086 u78 78),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1579,Z5815,Z1579,Z1579⟩,⟨(R u113 Z2602 113),Z7103,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3637⟩,⟨⟨Z1034,Z5205,Z1034,Z1034⟩,⟨Z1784,(R Z6478 u24 24),Z1784,Z1784⟩,⟨(R Z2837 u120 120),(R Z7426 u24 24),(R Z2837 u120 120),(R Z2837 u120 120)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4154 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u30 (R u22 Z1104 22) 30),Z5252,(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z1870,Z6718,Z1870,Z1870⟩,⟨(R u113 Z2937 113),Z7479,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u22 (R u8 Z261 8) 22),Z4652,(R u22 (R u8 Z261 8) 22),(R u22 (R u8 Z261 8) 22)⟩,⟨(R u30 Z1308 30),Z5405,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2179,Z6871,Z2179,Z2179⟩,⟨(R u109 Z3143 109),Z7628,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z551 107),Z5009,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1466,Z5653,Z1466,Z1466⟩,⟨(R u49 Z2499 49),(R Z6977 u24 24),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3351,Z7845,Z3351,Z3351⟩⟩,⟨⟨(R Z931 u86 86),(R Z5126 u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1603,(R Z6062 u92 92),Z1603,Z1603⟩,⟨Z2669,Z7171,Z2669,Z2669⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4220,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1168,Z5279,Z1168,Z1168⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6744,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2987,(R Z7508 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R Z349 u72 72),(R Z4914 u78 78),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1342,Z5531,Z1342,Z1342⟩,⟨(R u107 Z2232 107),(R Z6891 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7674 u24 24),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R Z615 u92 92),Z5041,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1518,Z5714,Z1518,Z1518⟩,⟨(R u113 Z2519 113),Z7012,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3500⟩,⟨⟨Z979,(R Z5150 u78 78),Z979,Z979⟩,⟨Z1620,Z6298,Z1620,Z1620⟩,⟨(R u113 Z2718 113),Z7244,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4444,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1188,Z5329,Z1188,Z1188⟩,⟨Z2006,Z6801,Z2006,Z2006⟩,⟨(R u107 Z3031 107),(R Z7567 u24 24),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u65 Z440 65),Z4940,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,Z5557,Z1397,Z1397⟩,⟨(R u107 Z2271 107),(R Z6936 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3260 u111 111),(R Z7742 u92 92),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z764,(R Z5070 u78 78),Z764,Z764⟩,⟨(R u30 (R u22 Z1536 22) 30),Z5771,(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨(R u113 Z2552 113),Z7033,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3581⟩,⟨⟨Z1004,(R Z5182 u78 78),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6422,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u56 Z2797 56),Z7406,(R u56 Z2797 56),(R u56 Z2797 56)⟩,Z3880⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4554,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1255,Z5363,Z1255,Z1255⟩,⟨(R u8 Z2056 8),(R Z6824 u24 24),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z3076,(R Z7594 u92 92),Z3076,Z3076⟩⟩,⟨⟨Z500,Z4977,Z500,Z500⟩,⟨Z1420,Z5606,Z1420,Z1420⟩,⟨(R u109 Z2326 109),Z6958,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u112 Z3296 112),Z7805,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5104 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1583,Z5860,Z1583,Z1583⟩,⟨(R u113 Z2612 113),(R Z7115 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3656⟩,⟨⟨(R Z1039 u92 92),Z5223,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u107 Z1819 107),(R Z6550 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2843 56),(R Z7430 u24 24),(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z4096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25827 ok25827)
