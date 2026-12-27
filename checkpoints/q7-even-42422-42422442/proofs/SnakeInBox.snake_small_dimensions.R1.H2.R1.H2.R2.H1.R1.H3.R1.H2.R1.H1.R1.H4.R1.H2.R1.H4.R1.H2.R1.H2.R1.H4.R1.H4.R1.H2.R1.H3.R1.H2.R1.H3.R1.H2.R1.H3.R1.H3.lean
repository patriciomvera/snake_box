import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s40236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114783927) (lf 1044912086343614476) (lf 57349)) (node (lf 10551960982613777399822) (lf 1116976278525206552) (lf 855787287454646320) (lf 10551960982613777399822)) (node (lf 12685107373) (lf 1143997876692320280) (lf 12685107373) (lf 12685107373)) (node (lf 1117012018828214424) (lf 1144027563506270286) (lf 1117012018828214424) (lf 1117012018828214424))) (node (node (lf 9739988966106397196292) (lf 3318163) (lf 6567779561946705330196) (lf 9739988966106397196292)) (node (lf 127555698213000) (lf 1144021519950659638) (lf 127555698213000) (lf 127555698213000)) (node (lf 6912860231) (lf 7822239236948668891180) (lf 6912860231) (lf 6912860231)) (node (lf 1597603) (lf 116011094507580) (lf 1597603) (lf 1597603))) (node (node (lf 10671480971) (lf 3408183) (lf 1098971778305130538) (lf 10671480971)) (node (lf 130854635782286) (lf 139651063988348) (lf 130854635782286) (lf 130854635782286)) (node (lf 121510062301325) (lf 112156629106740) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726091) (lf 1044951124644003900) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691175943) (lf 3309923) (lf 8707691955289546227748) (lf 3691175943)) (node (lf 101717107957911) (lf 9372026932528314974224) (lf 101717107957911) (lf 101717107957911)) (node (lf 8855378520966094717072) (lf 8855355991966666555450) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584211049) (lf 7674701293364533772296) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1204359) (lf 9187586568371679461560) (lf 7231970430594467725324) (lf 1204359)) (node (lf 10805780625) (lf 94562496708652) (lf 1099009158747635760) (lf 10805780625)) (node (lf 12819292319) (lf 954849988058710046) (lf 12819292319) (lf 12819292319)) (node (lf 1826971) (lf 1144030862041382996) (lf 1826971) (lf 1826971))) (node (node (lf 13490135177) (lf 3457297) (lf 828743699055116308) (lf 13490135177)) (node (lf 26941055131685) (lf 109964249792584) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 7822320301741961707564) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 950362886474530852) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398537) (lf 3277119) (lf 855785095008075832) (lf 44533509398537)) (node (lf 92484965266054652776169490) (lf 7527046280379342618640) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 61028197556295) (lf 136347495694388) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016824881924623630630956) (lf 7231754255613330292744) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10330573028832560988168) (lf 3342703) (lf 9002839861568947552294) (lf 10330573028832560988168)) (node (lf 1405189058262908980) (lf 7600833261072361553944) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 134705007206549) (lf 1080966173472718906) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192074449) (lf 6789068428839538032652) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 4630618117) (lf 8389566525) (lf 801728704132038670) (lf 4630618117)) (node (lf 10773348927599370608674) (lf 102265520603188) (lf 8560226096787239862322) (lf 10773348927599370608674)) (node (lf 12752224440) (lf 9150485867354883948574) (lf 12752224440) (lf 12752224440)) (node (lf 1810645) (lf 950373879711924232) (lf 1810645) (lf 1810645))) (node (node (lf 13624500363) (lf 3440927) (lf 9002839851673342902292) (lf 13624500363)) (node (lf 33538124849165) (lf 113262784675918) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560226109437932765320) (lf 954857685445673004) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 950362886877184042) (lf 16040911015) (lf 16040911015))) (node (node (lf 936828446616682632) (lf 3457357) (lf 1062977066146562152) (lf 936828446616682632)) (node (lf 33538661834773) (lf 819734303461523472) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523156041) (lf 900819989354315830) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994217999302828) (lf 936836692550746120) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1302683) (lf 3375485) (lf 6789203553321033809962) (lf 1302683)) (node (lf 33539064487979) (lf 7379517368183718068248) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777875) (lf 9371900862525073948744) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 1071944681640542220) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2617319431) (lf 8523849841) (lf 8560136005003482988558) (lf 2617319431)) (node (lf 1368199) (lf 8321925155) (lf 7674728343549600366652) (lf 1368199)) (node (lf 97926681079912863791333380) (lf 1116979577328959518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 950362884998135822) (lf 843843) (lf 843843))) (node (node (lf 13758472325) (lf 3162411) (lf 882795697656070180) (lf 13758472325)) (node (lf 1062944631225090188) (lf 131948912312387) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162629) (lf 100062001020980) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145189) (lf 129757338239024) (lf 16175145189) (lf 16175145189))) (node (node (lf 46732801155093) (lf 3473751) (lf 828752495148138532) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 918813497142902800) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192777) (lf 1080963973644025910) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 1062924286098276360) (lf 16175194343) (lf 16175194343))) (node (node (lf 12684894349) (lf 107212048171024) (lf 8707800044979138199594) (lf 12684894349)) (node (lf 138001528610987) (lf 9371846792941266337816) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288981) (lf 9371900864724097204300) (lf 6510288981) (lf 6510288981)) (node (lf 136355885498580) (lf 765688905688498188) (lf 136355885498580) (lf 136355885498580))))) (node (node (node (node (lf 90119) (lf 8121147449) (lf 6789203536828359393292) (lf 90119)) (node (lf 105014166282383) (lf 1144003925751349272) (lf 1062952873400696880) (lf 105014166282383)) (node (lf 1564735) (lf 1116976278794076184) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 1117005965608026190) (lf 761883) (lf 761883))) (node (node (lf 9740205143287027277828) (lf 3178761) (lf 8707601874500905631764) (lf 9740205143287027277828)) (node (lf 58827831861259) (lf 102265520914490) (lf 58827831861259) (lf 58827831861259)) (node (lf 13490512007) (lf 819749698503360556) (lf 13490512007) (lf 13490512007)) (node (lf 7852597349) (lf 129756533358700) (lf 7852597349) (lf 7852597349))) (node (node (lf 13892837519) (lf 3211577) (lf 104464342564912) (lf 13892837519)) (node (lf 167133284016172) (lf 8855121781696298680336) (lf 167133284016172) (lf 167133284016172)) (node (lf 130305886822541) (lf 1144026463994478644) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 1062952873400983612) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282175639) (lf 3228009) (lf 7674692301558441803812) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 6346391613663047041048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 696403) (lf 927843786141843514) (lf 696403) (lf 696403)) (node (lf 7584210993) (lf 8781587002582412951560) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1335435) (lf 8523849851) (lf 8781496932788888633356) (lf 1335435)) (node (lf 303139) (lf 94568939520044) (lf 8707691962986127622194) (lf 303139)) (node (lf 17114325151) (lf 86869740519454) (lf 17114325151) (lf 17114325151)) (node (lf 2056395) (lf 136347764326496) (lf 2056395) (lf 2056395))) (node (node (lf 2885787659) (lf 3227925) (lf 1062930883168043028) (lf 2885787659)) (node (lf 33538124898341) (lf 109964250021960) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485877768) (lf 900814491796176940) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 1004417077119418404) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035389090457605734408) (lf 3195205) (lf 882808891795603516) (lf 10035389090457605734408)) (node (lf 92487031319406406267060242) (lf 9150359758868735950864) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 100949364644900102929465358) (lf 131949717749812) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873101) (lf 7674485120582419595272) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 101715094446217) (lf 3277173) (lf 8707709970787567370278) (lf 101715094446217)) (node (lf 12416639129) (lf 9150359763266782461976) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406036) (lf 1144016568390221882) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507124990160) (lf 8707529812508821061644) (lf 132507124990160) (lf 132507124990160)))) (node (node (node (lf 9463472261) (lf 114852565098911132447113276) (lf 1098966279539032078) (lf 9463472261)) (node (lf 11611185285) (lf 113260637044788) (lf 9003056040948131495986) (lf 11611185285)) (node (lf 12617973920) (lf 918821193724297246) (lf 12617973920) (lf 12617973920)) (node (lf 1040479) (lf 122606285062156) (lf 1040479) (lf 1040479))) (node (node (lf 9887652990688889487364) (lf 3178789) (lf 8707709960891962720276) (lf 9887652990688889487364)) (node (lf 103915460059301) (lf 1117005970372755534) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 9371900847131911159852) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820872) (lf 950373881993625642) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1204243) (lf 3457359) (lf 6567788577942053109796) (lf 1204243)) (node (lf 64324987412501) (lf 837748701971038224) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412361) (lf 9150503894947532996662) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291535) (lf 7674584199774221926408) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671579275) (lf 3506557) (lf 9002812842170206535722) (lf 10671579275)) (node (lf 94905178124558541550665754) (lf 819738703387082776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777815) (lf 1144024264971386952) (lf 1777815) (lf 1777815)) (node (lf 68727597867093) (lf 738667307924226060) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 9597689991) (lf 8523751521) (lf 8781587005880947834894) (lf 9597689991)) (node (lf 11208532105) (lf 139648916504628) (lf 9002893916859104002108) (lf 11208532105)) (node (lf 125907840344261) (lf 837764092583641132) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 1004406080929234964) (lf 1925349) (lf 1925349))) (node (node (lf 43431850270731) (lf 3178801) (lf 1071946882005975076) (lf 43431850270731)) (node (lf 11476983951) (lf 13087244384) (lf 11476983951) (lf 11476983951)) (node (lf 100344827939109294114947140) (lf 1144014369366392884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 1004417078058942514) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10182981059645284720644) (lf 3490139) (lf 1044925280483147812) (lf 10182981059645284720644)) (node (lf 34638441930803) (lf 9371873810140984098832) (lf 34638441930803) (lf 34638441930803)) (node (lf 101553901283135817486237712) (lf 9150666024534118629430) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203773485263) (lf 8560090965708674318344) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14832279693) (lf 107212048400400) (lf 846774590507466800) (lf 14832279693)) (node (lf 9224227824150620029098) (lf 8855364980474223640600) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288969) (lf 1144026463994642508) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 7010528436916257636364) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 548875) (lf 8121032793) (lf 8560090967907697573900) (lf 548875)) (node (lf 8191210140627843104910) (lf 878304192522305566) (lf 1098982770468175920) (lf 8191210140627843104910)) (node (lf 69823216672799) (lf 6715389548831227346974) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007643) (lf 1117009263874277460) (lf 1007643) (lf 1007643))) (node (node (lf 110511187370119) (lf 3326217) (lf 6567806583544469602324) (lf 110511187370119)) (node (lf 90068884532266470469812234) (lf 1116994973108994106) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 7822257251347178405932) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 1004396186398179364) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175854093) (lf 3440955) (lf 129753110380592) (lf 26939175854093)) (node (lf 1369155862660481040) (lf 6346391609265000529936) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 8707800064226900869260) (lf 113258019799092) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 1099000917242314812) (lf 1941613) (lf 1941613))) (node (node (lf 12282224791) (lf 3195245) (lf 9002857874867945439268) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 711652310450946072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728659) (lf 9150539925943575281722) (lf 1728659) (lf 1728659)) (node (lf 7584194641) (lf 6789041407241773760524) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 7158066364012550996100) (lf 17114816747) (lf 8707908114877520871436) (lf 7158066364012550996100)) (node (lf 1351843) (lf 1116987276527599660) (lf 8707709977384637136946) (lf 1351843)) (node (lf 17114325179) (lf 9150404802561591132190) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 9372063014101892137072) (lf 1810525) (lf 1810525))) (node (node (lf 9597722763) (lf 3375385) (lf 7674647256766074994708) (lf 9597722763)) (node (lf 59927477723179) (lf 954875282128011340) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035269) (lf 8855355984270085161004) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 1099000915631702052) (lf 1892455) (lf 1892455))) (node (node (lf 88520417992841) (lf 3342661) (lf 1071960076145508412) (lf 88520417992841)) (node (lf 1089971177395601554) (lf 837748699420852240) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405666967695) (lf 139646433460276) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 6936642379230459625480) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7969822190145161576596) (lf 3375481) (lf 828755793683021866) (lf 7969822190145161576596)) (node (lf 136901614297241) (lf 837753097467363352) (lf 136901614297241) (lf 136901614297241)) (node (lf 729159) (lf 9150503904843137646664) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 87970325856268) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10000375941) (lf 115457101795695841518534718) (lf 6936741461720796839950) (lf 10000375941)) (node (lf 1368103) (lf 6442999860) (lf 8781496956978144444472) (lf 1368103)) (node (lf 1630403) (lf 9371900839435329765406) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 1004396184787566604) (lf 1826975) (lf 1826975))) (node (node (lf 9887797121270329483268) (lf 3309861) (lf 8707908119275567382548) (lf 9887797121270329483268)) (node (lf 130304812884139) (lf 116559172075604) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772262603) (lf 1144008871808598060) (lf 15772262603) (lf 15772262603)) (node (lf 13282196226605860044872) (lf 1098994318964588586) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10403094675) (lf 3391829) (lf 6567806592340562624548) (lf 10403094675)) (node (lf 31339638464533) (lf 7600959357463881646096) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412305) (lf 8855364996966898057270) (lf 53331750412305) (lf 53331750412305)) (node (lf 13503584177088541573198) (lf 6567806576947399835656) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10805797013) (lf 3506559) (lf 7231970447087142141994) (lf 10805797013)) (node (lf 105016045559979) (lf 837753100017549336) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827015) (lf 1117002667073142856) (lf 1827015) (lf 1827015)) (node (lf 112434676557187077582389300) (lf 7010501415318493364236) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 10134610055) (lf 8121098337) (lf 801728704534691860) (lf 10134610055)) (node (lf 15637733513) (lf 100066497658934) (lf 9002947960054632546364) (lf 15637733513)) (node (lf 117111747289221) (lf 94564442865708) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 116009483894820) (lf 1925351) (lf 1925351))) (node (node (lf 43432789794823) (lf 3162419) (lf 846768000148668454) (lf 43432789794823)) (node (lf 16040419471) (lf 1144046259834699888) (lf 16040419471) (lf 16040419471)) (node (lf 130306155323595) (lf 102262903357492) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150666052579048063176) (lf 1004417078461595704) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14295441557) (lf 3408225) (lf 6936777502612443775012) (lf 14295441557)) (node (lf 34638307680295) (lf 954842294161932304) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595529) (lf 9372062982216054931510) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911055) (lf 7674674271766769500168) (lf 16040911055) (lf 16040911055))) (node (node (lf 990879889287708812) (lf 878296495538143256) (lf 1062947375842476080) (lf 990879889287708812)) (node (lf 1548349) (lf 954846690329395224) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 1117004866096398412) (lf 5973286937) (lf 5973286937)) (node (lf 8523800631) (lf 8781415867995595816972) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1204357) (lf 136905641238713) (lf 7674674273965792755724) (lf 1204357)) (node (lf 1319071) (lf 89620801880094) (lf 1071984262045827120) (lf 1319071)) (node (lf 1564859) (lf 8855211861385427648542) (lf 1564859) (lf 1564859)) (node (lf 1810635) (lf 1080980467123880020) (lf 1810635) (lf 1810635))) (node (node (lf 10268778629) (lf 3293453) (lf 8560054943508725055508) (lf 10268778629)) (node (lf 12550758539) (lf 1144016570873266234) (lf 12550758539) (lf 12550758539)) (node (lf 57729259986953) (lf 837764097012875308) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1004400584444756004) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398543) (lf 3244349) (lf 846774597218435122) (lf 44533509398543)) (node (lf 32439150206995) (lf 9371657637358869921808) (lf 32439150206995) (lf 32439150206995)) (node (lf 1695823) (lf 1117009263874179124) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 6272523563778688778248) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10330428896601853558792) (lf 3162479) (lf 6936741474914936373286) (lf 10330428896601853558792)) (node (lf 66524279136309) (lf 774702702281457688) (lf 66524279136309) (lf 66524279136309)) (node (lf 102762089264516544363790356) (lf 1116994970223116346) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129454063665) (lf 6051198665889813790732) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 2483101701) (lf 1144052310303654074) (lf 8707529813608332689422) (lf 2483101701)) (node (lf 1351717) (lf 1144008874291871788) (lf 9002866889763781591090) (lf 1351717)) (node (lf 12819341473) (lf 8855274911780210950174) (lf 12819341473) (lf 12819341473)) (node (lf 6241820749) (lf 950352988990685192) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403045515) (lf 3490073) (lf 7231952420594004721684) (lf 10403045515)) (node (lf 59926672416805) (lf 1117004870861127756) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311039013001) (lf 8855364991469339918380) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 116009885630506) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697043081) (lf 3375433) (lf 1062953976402378814) (lf 114908697043081)) (node (lf 31339638579237) (lf 1116971880478572560) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125297806) (lf 837769594571014198) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152620) (lf 765699906710355976) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1269787) (lf 3506553) (lf 936842186350526506) (lf 1269787)) (node (lf 16711622809) (lf 1080947480969248792) (lf 16711622809) (lf 16711622809)) (node (lf 974919) (lf 927851482723237960) (lf 974919) (lf 974919)) (node (lf 16443662515) (lf 882793497290637324) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221666949) (lf 1148555359906676926) (lf 6936804512115580141582) (lf 13221666949)) (node (lf 1324114368157466630) (lf 136347495333923) (lf 9003074058645175894072) (lf 1324114368157466630)) (node (lf 55530505183301) (lf 1144001175227203614) (lf 55530505183301) (lf 55530505183301)) (node (lf 876645) (lf 950362884863918092) (lf 876645) (lf 876645))) (node (node (lf 9731940485) (lf 3227943) (lf 801730904363253796) (lf 9731940485)) (node (lf 130303739076749) (lf 116561319788628) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 1116987273910353964) (lf 15772246155) (lf 15772246155)) (node (lf 136904835915977) (lf 116011093688368) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7748434236364146507923) (lf 3539285) (lf 7674611236765148987428) (lf 7748434236364146507923)) (node (lf 64325524299813) (lf 9371846788543219826704) (lf 64325524299813) (lf 64325524299813)) (node (lf 44535388905489) (lf 954863183003811894) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192090831) (lf 801715503818473480) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12684845205) (lf 107212047810576) (lf 8781496949281563050026) (lf 12684845205)) (node (lf 103916399583387) (lf 9371783742546483036184) (lf 103916399583387) (lf 103916399583387)) (node (lf 1630359) (lf 927853681746493516) (lf 1630359) (lf 1630359)) (node (lf 136905641320661) (lf 8707601870102859120652) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 13745036271623) (lf 3219847) (lf 1062937482922655764) (lf 13745036271623)) (node (lf 15637880969) (lf 1116992774085738550) (lf 8781713131959281877052) (lf 15637880969)) (node (lf 8412670170696942895236) (lf 1144008871808237612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 14161281072) (lf 1925315) (lf 1925315))) (node (node (lf 87420906365063) (lf 3424565) (lf 846770199171924010) (lf 87420906365063)) (node (lf 16040583311) (lf 136352529088632) (lf 16040583311) (lf 16040583311)) (node (lf 130305886871693) (lf 1117002666804314164) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742763) (lf 1004407183125233724) (lf 7315742763) (lf 7315742763))) (node (node (lf 1237015) (lf 3539297) (lf 8707664933691781955620) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 79173159485456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912724066449) (lf 900822188377571386) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946281) (lf 8560136001704948105224) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 990895282853150860) (lf 107212585041944) (lf 882806686598234160) (lf 990895282853150860)) (node (lf 68723570810925) (lf 9371900836136794882072) (lf 68723570810925) (lf 68723570810925)) (node (lf 14564368537) (lf 954876379022393422) (lf 14564368537) (lf 14564368537)) (node (lf 16712130791) (lf 846753699786522636) (lf 16712130791) (lf 16712130791)))))) (node (node (node (node (node (lf 90117) (lf 9372063017957968363702) (lf 1062926485121531916) (lf 90117)) (node (lf 10551960982613777367054) (lf 1116999920173121560) (lf 882808885621522480) (lf 10551960982613777367054)) (node (lf 1548475) (lf 9150666008041444212760) (lf 1548475) (lf 1548475)) (node (lf 778333) (lf 9150666037728258162766) (lf 778333) (lf 778333))) (node (node (lf 9740205138888510980100) (lf 3326211) (lf 6789140490831622602772) (lf 9740205138888510980100)) (node (lf 127555698196616) (lf 900827140340645946) (lf 127555698196616) (lf 127555698196616)) (node (lf 6912794631) (lf 819749696624312364) (lf 6912794631) (lf 6912794631)) (node (lf 8929278100447367282850) (lf 122608164274236) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13892706443) (lf 3424567) (lf 97867272699952) (lf 13892706443)) (node (lf 130854635749518) (lf 6346364587667236257808) (lf 130854635749518) (lf 130854635749518)) (node (lf 130306155323533) (lf 1080976068271767604) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 1044957721713770556) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893331) (lf 3342691) (lf 9002839860469435924516) (lf 10268893331)) (node (lf 135802102669491) (lf 1116971880747565072) (lf 135802102669491) (lf 135802102669491)) (node (lf 1080978823360118928) (lf 918836586887086138) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129856913489) (lf 7674728314962298044424) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1335431) (lf 1121531562716496056) (lf 7674692288364302270476) (lf 1335431)) (node (lf 1319065) (lf 918828887084204067) (lf 6936804531906789441586) (lf 1319065)) (node (lf 17114325175) (lf 86867861471262) (lf 17114325175) (lf 17114325175)) (node (lf 1728715) (lf 1117024657037197408) (lf 1728715) (lf 1728715))) (node (node (lf 7379382255801213173892) (lf 3522833) (lf 846758097833033748) (lf 7379382255801213173892)) (node (lf 33538393350187) (lf 1080973874818842696) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729796874249) (lf 900814489917128748) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 846766896274964516) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035389073414974177288) (lf 3350935) (lf 1062950677867495480) (lf 10035389073414974177288)) (node (lf 92487031319406406334308386) (lf 7822194185559232315408) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 61028197523471) (lf 8322285620) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016382146554406048989228) (lf 7674476113383164837896) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10330573028832560971784) (lf 3482023) (lf 7231970444888118886438) (lf 10330573028832560971784)) (node (lf 1405189058262908952) (lf 7822194189957278826520) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 134704470204565) (lf 9372026955618059157562) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 6936642381429482881036) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 2483200005) (lf 8389500989) (lf 828750301896310798) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 109962102112308) (lf 8707800049377184710706) (lf 10773348923200854310916)) (node (lf 104466222612640) (lf 9371846796239801221150) (lf 104466222612640) (lf 104466222612640)) (node (lf 1810637) (lf 1004417075240370184) (lf 1810637) (lf 1810637))) (node (node (lf 1155085) (lf 3473695) (lf 7231970434992514236436) (lf 1155085)) (node (lf 59927477723173) (lf 1080977171206242382) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262138234951729288) (lf 8855392013067104190508) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 1004406082405629994) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 936836693155233932) (lf 3490125) (lf 1099008062188847212) (lf 936836693155233932)) (node (lf 64325524299827) (lf 8855256889685120040976) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750412365) (lf 7822338321638029361206) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 1062937482117349384) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 3391869) (lf 7231925411090868355114) (lf 1269907)) (node (lf 34638576115755) (lf 819738701508034584) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827033) (lf 1080973869248675912) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 1098966279404814348) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617368583) (lf 8523849825) (lf 8707709957593427836942) (lf 2617368583)) (node (lf 1892519) (lf 10939760692) (lf 8560172059089269456956) (lf 1892519)) (node (lf 97926681115941660810297348) (lf 9372062969021915398174) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 950349691261059092) (lf 942187) (lf 942187))) (node (node (lf 13758734477) (lf 3195179) (lf 936838893184614436) (lf 13758734477)) (node (lf 1062952877763674252) (lf 131954482479200) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388872717) (lf 1080963973643681844) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 950360688390766642) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46732801122309) (lf 3490135) (lf 846766893926055972) (lf 46732801122309)) (node (lf 93091568007182266614972436) (lf 8855364976076177129488) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53331750363153) (lf 1116992771199860790) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735759) (lf 6936777487219280986120) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14832377997) (lf 1080971122617221136) (lf 8707908131370195288106) (lf 14832377997)) (node (lf 102816351084699) (lf 918817893310365720) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385289) (lf 1080976068271931468) (lf 5973385289) (lf 5973385289)) (node (lf 1117027414004498644) (lf 6567806579146423091212) (lf 1117027414004498644) (lf 1117027414004498644))))) (node (node (node (node (lf 155655) (lf 8121131113) (lf 6936777489418304241676) (lf 155655)) (node (lf 105014031999119) (lf 1144021517937393688) (lf 1071960072789655600) (lf 105014031999119)) (node (lf 34638576148511) (lf 9372062965723380514840) (lf 34638576148511) (lf 34638576148511)) (node (lf 680011) (lf 9372062995410194464846) (lf 680011) (lf 680011))) (node (node (lf 84122371432583) (lf 3211529) (lf 9002749779680795328532) (lf 84122371432583)) (node (lf 10994520700901422022666) (lf 107214866743354) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15503843527) (lf 9371765739143089799212) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 129757338665068) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600770206283894702214) (lf 3277113) (lf 107762877497392) (lf 7600770206283894702214)) (node (lf 1369155862660481040) (lf 9150269686876188377104) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 130306960629901) (lf 113256140750900) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846250155) (lf 1062972120223285308) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671546515) (lf 3309929) (lf 8560136017098110894116) (lf 10671546515)) (node (lf 9076653869361651925158) (lf 7379409281792660979736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745107) (lf 9371873833230728282170) (lf 1745107) (lf 1745107)) (node (lf 7584194665) (lf 9002947931467330224136) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 1597579) (lf 8389615675) (lf 9002857861673805905932) (lf 1597579)) (node (lf 319523) (lf 107213927219244) (lf 9002839868166017318962) (lf 319523)) (node (lf 12819325111) (lf 1144001175226843166) (lf 12819325111) (lf 12819325111)) (node (lf 1663131) (lf 1144050653250650208) (lf 1663131) (lf 1663131))) (node (node (lf 2885804043) (lf 3277077) (lf 1098959680723877908) (lf 2885804043)) (node (lf 24741897609229) (lf 1144024267454660680) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485861384) (lf 9371846803936382615596) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 1062965521542905892) (lf 16443547813) (lf 16443547813))) (node (node (lf 79724190736521) (lf 3227973) (lf 936852087324147772) (lf 79724190736521)) (node (lf 133603213631667) (lf 774698309066784784) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644900102929432590) (lf 1144046255204073524) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873069) (lf 6272559592575707807752) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 101715631349897) (lf 3309941) (lf 8781496947082539794470) (lf 101715631349897)) (node (lf 16711622839) (lf 774702707113295896) (lf 16711622839) (lf 16711622839)) (node (lf 9002984002601856041108) (lf 7600977402648716738632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507124957392) (lf 9002677717688710758412) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 10000343173) (lf 2089087) (lf 6567779558648170446862) (lf 10000343173)) (node (lf 15369347237) (lf 116561319460916) (lf 9003074055346641010738) (lf 15369347237)) (node (lf 565315) (lf 954849988864278558) (lf 565315) (lf 565315)) (node (lf 778271) (lf 950349690724188172) (lf 778271) (lf 778271))) (node (node (lf 9887797105876965343236) (lf 3195173) (lf 8781496937186935144468) (lf 9887797105876965343236)) (node (lf 95119232770189) (lf 113260637421646) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 1080958476085887020) (lf 5302231115) (lf 5302231115)) (node (lf 13282196226605860044900) (lf 1044951123436044330) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 3422724115) (lf 3539279) (lf 6936723459416915230756) (lf 3422724115)) (node (lf 33538930286629) (lf 837748703850086416) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843434569) (lf 918834387863830582) (lf 62127843434569) (lf 62127843434569)) (node (lf 110621361578709332567834702) (lf 6936723444023752441864) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12550660251) (lf 3359103) (lf 6936804527508742930474) (lf 12550660251)) (node (lf 94905178124558541550600218) (lf 9371765728147973521432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728711) (lf 9150666034429723279432) (lf 1728711) (lf 1728711)) (node (lf 68727597867061) (lf 6567779557548658819084) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 10134560903) (lf 8389599345) (lf 738678309751390228) (lf 10134560903)) (node (lf 15637733541) (lf 139651063988276) (lf 8560226102284798001212) (lf 15637733541)) (node (lf 125908377215173) (lf 900814488306352172) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 1004410478975811604) (lf 1990885) (lf 1990885))) (node (node (lf 17043571204103) (lf 3211569) (lf 1098968479770247204) (lf 17043571204103)) (node (lf 16040419495) (lf 139651063988320) (lf 16040419495) (lf 16040419495)) (node (lf 100344237589254090412032012) (lf 102261024309300) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712081641) (lf 1062972119552196658) (lf 16712081641) (lf 16712081641))) (node (node (lf 10268876947) (lf 3539291) (lf 1062939679261065252) (lf 10268876947)) (node (lf 31339772796967) (lf 954842292282884112) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858317001) (lf 1080963974449463350) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718443) (lf 8707664918298619166728) (lf 17114718443) (lf 17114718443))) (node (node (lf 14832607381) (lf 1144003925214478352) (lf 855781789896425520) (lf 14832607381)) (node (lf 9224227824150620029082) (lf 9150512885654113337368) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120967257) (lf 9150666036628746534988) (lf 8120967257) (lf 8120967257)) (node (lf 8523817079) (lf 7231889365801174908940) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8121032761) (lf 8707664920497642422284) (lf 77978150488493595035746308)) (node (lf 8191210140627843072142) (lf 107212987695134) (lf 1098986069003108400) (lf 8191210140627843072142)) (node (lf 1432213954964701238) (lf 7379472335485979164702) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 104576584825608356753915930) (lf 116556554829908) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13490004103) (lf 3178765) (lf 6789167512429386874900) (lf 13490004103)) (node (lf 10994736881380117200906) (lf 1116999922454822970) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729259987013) (lf 837764095133827116) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 116009482977316) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898509) (lf 3506491) (lf 130852622024752) (lf 44531361898509)) (node (lf 1466419) (lf 711647912404434960) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 1144027563506122804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 59930564993069) (lf 1099008066416705644) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 6715326495144419672198) (lf 3244397) (lf 8707718976887310499876) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 9150296712871999160344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 954865383906115642) (lf 1744981) (lf 1744981)) (node (lf 7584194609) (lf 6936615359831718608908) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 1089541) (lf 17114816699) (lf 9003074034455920082956) (lf 1089541)) (node (lf 1368227) (lf 1116999921515298860) (lf 9002857882564526833714) (lf 1368227)) (node (lf 17114325175) (lf 819742001921966110) (lf 17114325175) (lf 17114325175)) (node (lf 6510321749) (lf 1144046255204171888) (lf 6510321749) (lf 6510321749))) (node (node (lf 10403029131) (lf 3408153) (lf 8707664924895688933396) (lf 10403029131)) (node (lf 59926403964941) (lf 954875284275494988) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455598217) (lf 9150503889449974857772) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 950352991003951142) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697059465) (lf 3162439) (lf 1098981673909780540) (lf 114908697059465)) (node (lf 1089973376418857106) (lf 927820693310439440) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 131405532717199) (lf 837769592691966006) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057627309) (lf 7674512142180183867400) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7969822186296669536392) (lf 3408249) (lf 846770192460939306) (lf 7969822186296669536392)) (node (lf 1515673) (lf 900803493190074392) (lf 1515673) (lf 1515673)) (node (lf 729111) (lf 918844283468480584) (lf 729111) (lf 729111)) (node (lf 111830139851395719213236274) (lf 801728703997820940) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 11074117765) (lf 140204578824383) (lf 846754799298150414) (lf 11074117765)) (node (lf 56628540137479) (lf 13087014964) (lf 9002857885863061717048) (lf 56628540137479)) (node (lf 1663171) (lf 1080950779504492574) (lf 1663171) (lf 1663171)) (node (lf 6510321745) (lf 116007872364556) (lf 6510321745) (lf 6510321745))) (node (node (lf 9731940491) (lf 3326245) (lf 9003074038853966594068) (lf 9731940491)) (node (lf 130303739125901) (lf 116561319559252) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 9150666019036560490540) (lf 13758980235) (lf 13758980235)) (node (lf 13282196226605860028488) (lf 122607492284464) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 12013707411) (lf 3424597) (lf 6789167521225479897124) (lf 12013707411)) (node (lf 64325255864357) (lf 900799096754339856) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843434513) (lf 9150512902146787754038) (lf 62127843434513) (lf 62127843434513)) (node (lf 13503584177088541540430) (lf 6936741458422261956616) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10805797005) (lf 3539327) (lf 7674692304856976687146) (lf 10805797005)) (node (lf 103916399648939) (lf 8855274908481676066840) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023647) (lf 9372062992111659581512) (lf 2023647) (lf 2023647)) (node (lf 112434528969722038816768052) (lf 7231862344203410636812) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 11208351879) (lf 3162371) (lf 828750302298963988) (lf 11208351879)) (node (lf 12416491657) (lf 107214598307894) (lf 8707908141265799938108) (lf 12416491657)) (node (lf 8412670172896167502018) (lf 1080958476085526572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 122606553661476) (lf 1990887) (lf 1990887))) (node (node (lf 9961593089371192508422) (lf 3195187) (lf 93469226172458) (lf 9961593089371192508422)) (node (lf 12819161231) (lf 136347764326435) (lf 12819161231) (lf 12819161231)) (node (lf 114912724082829) (lf 1144016568389681204) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 1062972119954849848) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235077) (lf 3440993) (lf 7010564478907416199204) (lf 117108257235077)) (node (lf 34638307581975) (lf 9371900831738748370960) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912858284177) (lf 1144014369366966326) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114718415) (lf 7010609499510527197192) (lf 17114718415) (lf 17114718415))) (node (node (lf 990895282853200020) (lf 837759151089598488) (lf 1098976173398310960) (lf 990895282853200020)) (node (lf 33539064504365) (lf 8855392002071987912728) (lf 33539064504365) (lf 33539064504365)) (node (lf 8120901657) (lf 9372062994310682837068) (lf 8120901657) (lf 8120901657)) (node (lf 7986798647) (lf 9002776796880513089548) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1335429) (lf 1121531563521933528) (lf 8707691942095406694412) (lf 1335429)) (node (lf 88521357598865) (lf 107212987924510) (lf 1099005860212703280) (lf 88521357598865)) (node (lf 12819325087) (lf 9150359766565317345310) (lf 12819325087) (lf 12819325087)) (node (lf 2056413) (lf 9372026969911710318676) (lf 2056413) (lf 2056413))) (node (node (lf 10268844169) (lf 3326221) (lf 8707628896098669903892) (lf 10268844169)) (node (lf 15772115115) (lf 1144021520219095098) (lf 15772115115) (lf 15772115115)) (node (lf 57729796874309) (lf 9371783753541599313964) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 950360687451242532) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175837705) (lf 3277117) (lf 855781796473192498) (lf 26939175837705)) (node (lf 63225878454323) (lf 774698304234946576) (lf 63225878454323) (lf 63225878454323)) (node (lf 44535523139655) (lf 116556554731572) (lf 44535523139655) (lf 44535523139655)) (node (lf 59930162339885) (lf 630578717843881992) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10330573011789929414664) (lf 3211631) (lf 8707628905994274553894) (lf 10330573011789929414664)) (node (lf 66524279136281) (lf 6715389545532692463640) (lf 66524279136281) (lf 66524279136281)) (node (lf 102762974726248130400632852) (lf 102262903668794) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7583965233) (lf 6272559594774731063308) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 4630585349) (lf 8389615725) (lf 738678309348737038) (lf 4630585349)) (node (lf 29140078338053) (lf 1144021519279570988) (lf 7674728338052042227762) (lf 29140078338053)) (node (lf 12819308705) (lf 9150422816960100646942) (lf 12819308705) (lf 12819308705)) (node (lf 8389369941) (lf 1004400582565707784) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476787339) (lf 3522841) (lf 7674674278363839266836) (lf 11476787339)) (node (lf 33538393350157) (lf 112161125793868) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107132035209) (lf 9150512896649229615148) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 122606955397162) (lf 6912794663) (lf 6912794663))) (node (node (lf 114909770817677) (lf 3424585) (lf 1098982773421408318) (lf 114909770817677)) (node (lf 31339638579221) (lf 79173159125008) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125265038) (lf 9371783759039157452854) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855504637150434525356) (lf 87970057420808) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2080595987) (lf 3539321) (lf 1044928579018031146) (lf 2080595987)) (node (lf 1531963) (lf 1116976278525083672) (lf 1531963) (lf 1531963)) (node (lf 581655) (lf 9371873840927309676616) (lf 581655) (lf 581655)) (node (lf 16846348531) (lf 936836692819181580) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 13221798021) (lf 1148553160883421374) (lf 7674674275065304383502) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 136350381572148) (lf 8560145037491505184828) (lf 10847144912192639614982)) (node (lf 42336097181701) (lf 9150666011339979096094) (lf 42336097181701) (lf 42336097181701)) (node (lf 827459) (lf 1004406080392364044) (lf 827459) (lf 827459))) (node (node (lf 11611021453) (lf 3260711) (lf 828752502127525924) (lf 11611021453)) (node (lf 130304812884109) (lf 1144030866671910996) (lf 130304812884109) (lf 130304812884109)) (node (lf 8634004080183119200394) (lf 9372062976718496792620) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016103) (lf 103360468844592) (lf 16712016103) (lf 16712016103))) (node (node (lf 1220629) (lf 3359063) (lf 8707628904894762926116) (lf 1220629)) (node (lf 64325524299797) (lf 7600977371862391160848) (lf 64325524299797) (lf 64325524299797)) (node (lf 62128917192781) (lf 8855392018564662329398) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 828737101985349640) (lf 16175194347) (lf 16175194347))) (node (node (lf 12684845197) (lf 878301992559493136) (lf 9002857878166480322602) (lf 12684845197)) (node (lf 138001394393259) (lf 7600959361861928157208) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023575) (lf 954875277631717452) (lf 2023575) (lf 2023575)) (node (lf 136905641205973) (lf 9002749775282748817420) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 40133315338247) (lf 3252619) (lf 1098966279941685268) (lf 40133315338247)) (node (lf 101166211170440) (lf 1116999922186387510) (lf 9003074060844199149628) (lf 101166211170440)) (node (lf 8412670172895966150788) (lf 6863008545114027376684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 14966587440) (lf 1925283) (lf 1925283))) (node (node (lf 9731956871) (lf 3506485) (lf 882798996190953514) (lf 9731956871)) (node (lf 104465014505614) (lf 1144050655733727352) (lf 104465014505614) (lf 104465014505614)) (node (lf 130306155323589) (lf 109959484866612) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960491) (lf 1004410481660166204) (lf 7449960491) (lf 7449960491))) (node (node (lf 2080579607) (lf 3162467) (lf 9002812838871671652388) (lf 2080579607)) (node (lf 93696104730989123407757334) (lf 1143993478645809168) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178579089) (lf 9371846811632964010042) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584211053) (lf 8707709954294892953608) (lf 7584211053) (lf 7584211053))) (node (node (lf 1302559) (lf 1080971123154092056) (lf 1044936275599491120) (lf 1302559)) (node (lf 1423171021246464044) (lf 1080947480969609240) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 16711885001) (lf 9371900865823608832078) (lf 16711885001) (lf 16711885001)) (node (lf 16712130743) (lf 855760899175481356) (lf 16712130743) (lf 16712130743)))))) (node (node (node (node (node (lf 155653) (lf 2039929) (lf 1071933684510490636) (lf 155653)) (node (lf 86441664369572064459407374) (lf 89620399226904) (lf 936852081955274800) (lf 86441664369572064459407374)) (node (lf 12685107373) (lf 1080947481775046680) (lf 12685107373) (lf 12685107373)) (node (lf 761939) (lf 1080977168588996686) (lf 761939) (lf 761939))) (node (node (lf 9740205143286557491204) (lf 3350935) (lf 6936714443421567451156) (lf 9740205143286557491204)) (node (lf 1400875) (lf 918841538850160698) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 8855256905078282829868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 104464342736958) (lf 1876069) (lf 1876069))) (node (node (lf 10671480967) (lf 3506487) (lf 101165807632432) (lf 10671480967)) (node (lf 62125695672337) (lf 7526956208386795044880) (lf 62125695672337) (lf 62125695672337)) (node (lf 130306960629957) (lf 1117004865827602484) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846282987) (lf 1062952873400885308) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671562903) (lf 3178857) (lf 7010609514903689986084) (lf 10671562903)) (node (lf 105015777091751) (lf 9372062961325334003728) (lf 105015777091751) (lf 105015777091751)) (node (lf 1080978823360086160) (lf 8855364999165921312826) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 62129856913457) (lf 8560226073697495678984) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1597575) (lf 1121530463204868280) (lf 8560136003903971360780) (lf 1597575)) (node (lf 1319057) (lf 918828892922937388) (lf 7674674294856513683506) (lf 1319057)) (node (lf 1564831) (lf 1080950779504132126) (lf 1564831) (lf 1564831)) (node (lf 2056403) (lf 131949717749856) (lf 2056403) (lf 2056403))) (node (node (lf 1138699) (lf 3178773) (lf 882786895388868628) (lf 1138699)) (node (lf 26941055131661) (lf 1117002671837872200) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485877828) (lf 8855337969871575646252) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 1004406082002976804) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389090457605750796) (lf 3547567) (lf 1098979474886524984) (lf 10035389090457605750796)) (node (lf 92487031301390908245950482) (lf 774698307187736592) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465414) (lf 139646433230900) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824868412175078228012) (lf 720654014831771656) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 88520954912905) (lf 3391859) (lf 7674692302657953431590) (lf 88520954912905)) (node (lf 1405189058262892568) (lf 774702705234247704) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 9003002018649834406084) (lf 1116994970491748410) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507124990184) (lf 7231790286609372577804) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 4630683653) (lf 8389369917) (lf 846764700405825550) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 109964249595956) (lf 9002947954557074407474) (lf 10773348927598900822020)) (node (lf 12752224416) (lf 7822338308443889827870) (lf 12752224416) (lf 12752224416)) (node (lf 794719) (lf 1004384090159480844) (lf 794719) (lf 794719))) (node (node (lf 42332338626571) (lf 3490079) (lf 7674692292762348781588) (lf 42332338626571)) (node (lf 59926403915789) (lf 1080977173353726030) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769480) (lf 9150539918246993887276) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 950363986388828202) (lf 1908841) (lf 1908841))) (node (node (lf 936836693155233928) (lf 3359055) (lf 6272640672762163413028) (lf 936836693155233928)) (node (lf 29140480991253) (lf 819734305340571664) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843434573) (lf 918834385984782390) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574799) (lf 6936714436824497684488) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269899) (lf 3416479) (lf 8560090984400371990570) (lf 1269899)) (node (lf 94902964506261946789871642) (lf 8855256894083166552088) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1777863) (lf 1117002666804510792) (lf 1777863) (lf 1777863)) (node (lf 68727329415221) (lf 6125057699778824273932) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 4764852231) (lf 8523817073) (lf 8781496933888400261134) (lf 4764852231)) (node (lf 12282290311) (lf 8322048052) (lf 8707746011679214305340) (lf 12282290311)) (node (lf 97926681115943859833552900) (lf 1144001175227432990) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 1004392886789505044) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046280383705464964) (lf 3244331) (lf 1044925284241702948) (lf 7527046280383705464964)) (node (lf 1062952877763625100) (lf 136350381572192) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162573) (lf 1116992771199516724) (lf 59928820162573) (lf 59928820162573)) (node (lf 16712016101) (lf 1004403883919212594) (lf 16712016101) (lf 16712016101))) (node (node (lf 10182836929063844724740) (lf 3359067) (lf 855774093315014692) (lf 10182836929063844724740)) (node (lf 93091568025198314593222676) (lf 9150512881256066826256) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62127843385361) (lf 100063880413238) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114734831) (lf 7231925392399170682888) (lf 17114734831) (lf 17114734831))) (node (node (lf 14832607393) (lf 1116999919636250640) (lf 9003074050948594499626) (lf 14832607393)) (node (lf 138001260109995) (lf 8855355973274968883224) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901717) (lf 1117004865827766348) (lf 8120901717) (lf 8120901717)) (node (lf 134706416615636) (lf 6789167508031340363788) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 548871) (lf 8121131065) (lf 7010564465713276665868) (lf 548871)) (node (lf 8191075032088930599054) (lf 819744752982736926) (lf 1098981670956531760) (lf 8191075032088930599054)) (node (lf 69823216705591) (lf 1143997876692549656) (lf 69823216705591) (lf 69823216705591)) (node (lf 679963) (lf 1144027563506499662) (lf 679963) (lf 679963))) (node (node (lf 9731907719) (lf 3227913) (lf 6936723450620822208532) (lf 9731907719)) (node (lf 10994736881380184383522) (lf 1080966176089964602) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 13893165191) (lf 7379535393577343860780) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 134155385176180) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 3359035) (lf 114359947362352) (lf 1187857)) (node (lf 1369155862660481040) (lf 684626316519211024) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 8707854109071898132676) (lf 1080977167783411764) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 1071979319478042684) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282159251) (lf 3342697) (lf 8707709969688055742500) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 7526983234382605828120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728707) (lf 954865382027067450) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 720654015100207116) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1335443) (lf 8523833403) (lf 8707718963693170966540) (lf 1335443)) (node (lf 352291) (lf 1080958479508570156) (lf 7674692309255023198258) (lf 352291)) (node (lf 140200551866551) (lf 819742000042917918) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056347) (lf 139646433460320) (lf 2056347) (lf 2056347))) (node (node (lf 5033287691) (lf 3293461) (lf 6789203541226405904404) (lf 5033287691)) (node (lf 59926403964965) (lf 1144024269602144328) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147973) (lf 7822338316140471222316) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 1062972118612672548) (lf 15369543845) (lf 15369543845))) (node (node (lf 88520417992845) (lf 3260741) (lf 1044938478381236284) (lf 88520417992845)) (node (lf 837769598262853778) (lf 9371720687753653223440) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 131405666967755) (lf 136347764326452) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307900154029) (lf 666607514862911496) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6789122479188201341064) (lf 3342709) (lf 9002857875967457067046) (lf 6789122479188201341064)) (node (lf 12416639129) (lf 9371720692151699734552) (lf 12416639129) (lf 12416639129)) (node (lf 9003002017000365523092) (lf 918844281589432392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506990739664) (lf 738678309214519308) (lf 132506990739664) (lf 132506990739664)))) (node (node (node (lf 11074084997) (lf 8523800687) (lf 6936714440123032567822) (lf 11074084997)) (node (lf 15369281669) (lf 6442876963) (lf 7674692312553558081592) (lf 15369281669)) (node (lf 581699) (lf 9150539910550412492830) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 1004392886252634124) (lf 1827023) (lf 1827023))) (node (node (lf 81000834017446539126980612) (lf 3227941) (lf 9002857866071852417044) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 113262784905294) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181295691) (lf 1116987273641721900) (lf 7181295691) (lf 7181295691)) (node (lf 13282160193960349040712) (lf 1062965521945559082) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3422773267) (lf 3244369) (lf 9002758795676143108132) (lf 3422773267)) (node (lf 33538930286613) (lf 9371783738148436525072) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535523123217) (lf 9371864823832450269238) (lf 44535523123217) (lf 44535523123217)) (node (lf 13503584177088541573222) (lf 7674593206973476683784) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12550627475) (lf 3383707) (lf 8707691958588081111082) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 7379535382582227583000) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023635) (lf 1080973870054113352) (lf 2023635) (lf 2023635)) (node (lf 66528305913909) (lf 6789140486433576091660) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 11208302727) (lf 8389599329) (lf 765699907515662356) (lf 11208302727)) (node (lf 12416508041) (lf 878304194132918326) (lf 8707800054874742849596) (lf 12416508041)) (node (lf 117111478853765) (lf 918828887084269612) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 1004417076045676564) (lf 1876163) (lf 1876163))) (node (node (lf 43432789811215) (lf 3244337) (lf 765703206855852070) (lf 43432789811215)) (node (lf 12819193999) (lf 1117024662070427760) (lf 12819193999) (lf 12819193999)) (node (lf 100344827939109294114947084) (lf 1080966172666970164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145161) (lf 1098994319501459506) (lf 16175145161) (lf 16175145161))) (node (node (lf 14295408787) (lf 3318163) (lf 1098968476816900132) (lf 14295408787)) (node (lf 34638441930791) (lf 8855391997673941401616) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595533) (lf 9372026953419035902006) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452495) (lf 8781451894593591590920) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14832607373) (lf 1144021517400522768) (lf 882803388063301680) (lf 14832607373)) (node (lf 9224227824150619963546) (lf 927825094444171288) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288921) (lf 1080976069077368908) (lf 6510288921) (lf 6510288921)) (node (lf 8121147447) (lf 7674611223571009454092) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1106053) (lf 113643491687329514818043960) (lf 9002812825677532119052) (lf 1106053)) (node (lf 10805829785) (lf 1080971123556745246) (lf 1062963868517138480) (lf 10805829785)) (node (lf 1432213954964701214) (lf 7822194193255813709854) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1827037) (lf 1144030862041153620) (lf 1827037) (lf 1827037))) (node (node (lf 84122371432581) (lf 3195149) (lf 6936741465019331723284) (lf 84122371432581)) (node (lf 12550774955) (lf 102265521143866) (lf 12550774955) (lf 12550774955)) (node (lf 40136939708425) (lf 8855274919476792344620) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 122606552743972) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175854089) (lf 3178813) (lf 134151156957232) (lf 26939175854089)) (node (lf 32439284441139) (lf 8855148803294062952464) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854107422429315212) (lf 116554675683380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 5460866824533992112136) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1253401) (lf 3309933) (lf 9002947946860493013028) (lf 1253401)) (node (lf 1515577) (lf 711652312329994264) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 9371900854828492554298) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161873) (lf 8707502790911056789516) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 872488965) (lf 16846315707) (lf 6789068429939049660430) (lf 872488965)) (node (lf 1400995) (lf 94568939749420) (lf 7674701316454277955634) (lf 1400995)) (node (lf 17114325151) (lf 9371765731446508404766) (lf 17114325151) (lf 17114325151)) (node (lf 6510321741) (lf 1144050653250683000) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476770955) (lf 3424537) (lf 9002812830075578630164) (lf 11476770955)) (node (lf 33538393350181) (lf 112163273048140) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906181) (lf 918828890305691692) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 950362886608748582) (lf 7047274567) (lf 7047274567))) (node (node (lf 114909770817679) (lf 3293511) (lf 882809991307231294) (lf 114909770817679)) (node (lf 8929061901273685835922) (lf 79171280076816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092566125297862) (lf 8855274924974350483510) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307497500845) (lf 8707529810309797806088) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7969822190145161576584) (lf 3424633) (lf 855777391849898026) (lf 7969822190145161576584)) (node (lf 2039993) (lf 954846689523826712) (lf 2039993) (lf 2039993)) (node (lf 680007) (lf 8855365006862502707272) (lf 680007) (lf 680007)) (node (lf 16577896691) (lf 828750301762093068) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221601413) (lf 1148555360443678942) (lf 6936777490517815869454) (lf 13221601413)) (node (lf 1324087979878400006) (lf 131952334995508) (lf 9002866893062316474424) (lf 1324087979878400006)) (node (lf 1613893) (lf 1116979577060327454) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 122604942131212) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11610988683) (lf 3162407) (lf 765702107344224292) (lf 11610988683)) (node (lf 103915460010125) (lf 1117009266760155220) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772278987) (lf 1080958476891324460) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803303) (lf 122607894986800) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013723795) (lf 3473749) (lf 6936741473815424745508) (lf 12013723795)) (node (lf 64325255864341) (lf 8855337954478412857360) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 927841587118587958) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584176538450182222) (lf 7674611221371986198536) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12684894363) (lf 79168327147536) (lf 8560136020396645777450) (lf 12684894363)) (node (lf 103916399648923) (lf 9150422813661565763608) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826967) (lf 1144024264971616328) (lf 1826967) (lf 1826967)) (node (lf 112434676543674628493180980) (lf 7674584201973245181964) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 846764700808478740) (lf 7305658333200028598407)) (node (lf 15637880997) (lf 1080963977066709046) (lf 8781695117560772362300) (lf 15637880997)) (node (lf 7822338331541218279556) (lf 1116987273641361452) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 116009886548010) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365067) (lf 3227955) (lf 801734202898137130) (lf 87420906365067)) (node (lf 16040583335) (lf 136350381604984) (lf 16040583335) (lf 16040583335)) (node (lf 130305886871749) (lf 109957605818420) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 1098994319904112696) (lf 7449976939) (lf 7449976939))) (node (node (lf 14295408773) (lf 3490145) (lf 7674647265562168016932) (lf 14295408773)) (node (lf 65425170161703) (lf 1080943082923098128) (lf 65425170161703) (lf 65425170161703)) (node (lf 132505178595473) (lf 8855337977568157040698) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762366017742) (lf 7231970428395444469768) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 990895282853200012) (lf 878304192119652376) (lf 846777889042399280) (lf 990895282853200012)) (node (lf 68723570860085) (lf 9150539907251877609496) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564368585) (lf 1144026463994871884) (lf 14564368585) (lf 14564368585)) (node (lf 16712130803) (lf 801717702841729036) (lf 16712130803) (lf 16712130803))))) (node (node (node (node (lf 1597573) (lf 1121531563521933496) (lf 9002839847275296391180) (lf 1597573)) (node (lf 10805829785) (lf 1144003926154002462) (lf 1071986461069115440) (lf 10805829785)) (node (lf 17114325179) (lf 774706005648179230) (lf 17114325179) (lf 17114325179)) (node (lf 1810587) (lf 1117009264142909524) (lf 1810587) (lf 1810587))) (node (node (lf 110511187435657) (lf 3162383) (lf 9002776801278559600660) (lf 110511187435657)) (node (lf 8633913990596238000266) (lf 918844288233209928) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120437257) (lf 7527172396562072010796) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 1004403882979688484) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361882121) (lf 3162431) (lf 1062947379332612146) (lf 44531361882121)) (node (lf 32439284424723) (lf 6715389541134645952528) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535523139599) (lf 1144030862041055284) (lf 44535523139599) (lf 44535523139599)) (node (lf 68726792233005) (lf 6567671468958578475016) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10330573028832560988180) (lf 3244399) (lf 846767993437683750) (lf 10330573028832560988180)) (node (lf 66524279119897) (lf 6862963498122637312024) (lf 66524279119897) (lf 66524279119897)) (node (lf 102762974708232082422267924) (lf 1144016568389992506) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107241) (lf 666609713886167052) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1409392645) (lf 8389615677) (lf 765699907113009166) (lf 1409392645)) (node (lf 55528894341157) (lf 100066497314868) (lf 8560172053591711318066) (lf 55528894341157)) (node (lf 12685090977) (lf 837756400431480862) (lf 12685090977) (lf 12685090977)) (node (lf 8389369933) (lf 950362884595482632) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624270987) (lf 3359007) (lf 8560117993903508357140) (lf 13624270987)) (node (lf 59927477755949) (lf 112163273277516) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443769540) (lf 927836089560449068) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 950357389318963242) (lf 16040927463) (lf 16040927463))) (node (node (lf 114909770817673) (lf 3391821) (lf 936856485370658884) (lf 114909770817673)) (node (lf 64325255864371) (lf 1143993478645448720) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092016033906830) (lf 900819987475267638) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218401956012) (lf 828750301493657608) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 2080595979) (lf 3187075) (lf 1062942977795948586) (lf 2080595979)) (node (lf 34638710399027) (lf 83571205636120) (lf 34638710399027) (lf 34638710399027)) (node (lf 974871) (lf 9150539933640156676168) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 1044923083876270092) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1105927) (lf 9408965512754617893054) (lf 7231970431693979353102) (lf 1105927)) (node (lf 10847144912192639614982) (lf 136347495456820) (lf 8707718990081450033212) (lf 10847144912192639614982)) (node (lf 55531042086981) (lf 1080950780309930014) (lf 55531042086981) (lf 55531042086981)) (node (lf 876647) (lf 122606285078542) (lf 876647) (lf 876647))) (node (node (lf 13758505101) (lf 3309863) (lf 846766900637040676) (lf 13758505101)) (node (lf 846771849111306380) (lf 131948912312355) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 1144008871808827436) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 122608163455024) (lf 15638257865) (lf 15638257865))) (node (node (lf 46730922074131) (lf 3408215) (lf 9002776810074652622884) (lf 46730922074131)) (node (lf 64324987297813) (lf 918813495263854608) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 9150539923744552026166) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735783) (lf 846751500763267080) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805747853) (lf 837759150552727568) (lf 8707718980185845383210) (lf 10805747853)) (node (lf 105015911276715) (lf 7822320290746845429784) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002143725928598) (lf 9150539935839179931724) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1117027414004498644) (lf 6567788564747913576460) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 13745036271621) (lf 3260675) (lf 6272631656766815633428) (lf 13745036271621)) (node (lf 127555698213028) (lf 100066497888310) (lf 9003083068043453907004) (lf 127555698213028)) (node (lf 1630279) (lf 7379517379178834346028) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 122607493185586) (lf 1990851) (lf 1990851))) (node (node (lf 10671497359) (lf 3522869) (lf 1044928582776586282) (lf 10671497359)) (node (lf 130854635782310) (lf 1144050657881211000) (lf 130854635782310) (lf 130854635782310)) (node (lf 114912724033677) (lf 1144024264971190324) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 950373883201585212) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691192343) (lf 3195235) (lf 6936804524210208047140) (lf 3691192343)) (node (lf 105015777091763) (lf 9150666003643397701648) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178546321) (lf 7822338323837052616762) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946257) (lf 8781496930589865377800) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10551960965571011592206) (lf 1116976278524944408) (lf 1062950674377408560) (lf 10551960965571011592206)) (node (lf 11658900734477227950124) (lf 1116976278525444120) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 14564270233) (lf 1080977167783559246) (lf 14564270233) (lf 14564270233)) (node (lf 17114783987) (lf 882782497342357516) (lf 17114783987) (lf 17114783987)))))) (node (node (node (node (node (lf 548869) (lf 8121147497) (lf 1098955282677366796) (lf 548869)) (node (lf 88521357582479) (lf 107212585271320) (lf 1044938474622779440) (lf 88521357582479)) (node (lf 1548461) (lf 9372026936926361485336) (lf 1548461) (lf 1548461)) (node (lf 761931) (lf 9372026966613175435342) (lf 761931) (lf 761931))) (node (node (lf 9740205143287027277830) (lf 3547567) (lf 7674584206371291693076) (lf 9740205143287027277830)) (node (lf 58827831877675) (lf 954870335869190202) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893181639) (lf 9150404810258172526636) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 122608701145156) (lf 7315726437) (lf 7315726437))) (node (node (lf 13892706439) (lf 3178809) (lf 103364830920752) (lf 13892706439)) (node (lf 167129056116752) (lf 684626314640162832) (lf 167129056116752) (lf 167129056116752)) (node (lf 121509793800333) (lf 112158508154932) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 1062965523153518652) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268893319) (lf 3211625) (lf 7231970443788607258660) (lf 10268893319)) (node (lf 105015642841255) (lf 1143993478646038544) (lf 105015642841255) (lf 105015642841255)) (node (lf 1080978823225868432) (lf 9150512904345811009594) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7584211025) (lf 8707800026287440527368) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 1204363) (lf 2056315) (lf 8707709956493916209164) (lf 1204363)) (node (lf 10805780625) (lf 927848737165393964) (lf 8560118010396182773810) (lf 10805780625)) (node (lf 2089151) (lf 1116979577059967006) (lf 2089151) (lf 2089151)) (node (lf 1728667) (lf 1144046255204073568) (lf 1728667) (lf 1728667))) (node (node (lf 1006739467) (lf 3195157) (lf 1044916484390125588) (lf 1006739467)) (node (lf 59926672416811) (lf 109962102538312) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135164195684672269221896) (lf 9150485875051465343020) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 950373881590972452) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389090457605750792) (lf 3178821) (lf 855787294031331388) (lf 10035389090457605750792)) (node (lf 92487031319405306755432466) (lf 8855211853688846254096) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100948774286038799349235726) (lf 1117024657037197364) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824881924623227781164) (lf 6936615357632695353352) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 101715631349909) (lf 3195253) (lf 8560136018197622521894) (lf 101715631349909)) (node (lf 1515703) (lf 8855211858086892765208) (lf 1515703) (lf 1515703)) (node (lf 8117540287063797563540) (lf 9372062984415078187066) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 8559955859918876213260) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 4630814725) (lf 68727329366077) (lf 1062937482520002574) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 112163272884276) (lf 8707908135768241799218) (lf 88255274414894044026257412)) (node (lf 12752191648) (lf 8855355976573503766558) (lf 12752191648) (lf 12752191648)) (node (lf 778319) (lf 116009215295500) (lf 778319) (lf 778319))) (node (node (lf 42334217707533) (lf 3522847) (lf 8560136008302017871892) (lf 42334217707533)) (node (lf 59927477723149) (lf 1117005968225271886) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560262142083443753096) (lf 954857687324721196) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500755017) (lf 950367284923760682) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 936836693155217544) (lf 3440975) (lf 747687701318516772) (lf 936836693155217544)) (node (lf 64324987412517) (lf 9371765723749927010320) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523155985) (lf 8855355989767643299894) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438324303) (lf 7231862342004387381256) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1532059) (lf 3441021) (lf 8707664936990316838954) (lf 1532059)) (node (lf 94905178124558541550665770) (lf 9150404799263056248856) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023641) (lf 109959485063240) (lf 2023641) (lf 2023641)) (node (lf 64329148440629) (lf 6272631652368769122316) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 4765048839) (lf 8523817057) (lf 9002857862773317533710) (lf 4765048839)) (node (lf 12416508069) (lf 13087244340) (lf 8781532987974186729532) (lf 12416508069)) (node (lf 117111747322053) (lf 819749693805723692) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 950352989795991572) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 3326251) (lf 1062939682751217700) (lf 1171471)) (node (lf 12819194023) (lf 136352529055840) (lf 12819194023) (lf 12819194023)) (node (lf 59928551661581) (lf 100063880069172) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 1004406082942500914) (lf 15638241481) (lf 15638241481))) (node (node (lf 10182981059645083369476) (lf 3391835) (lf 936838887815643172) (lf 10182981059645083369476)) (node (lf 1499191) (lf 927820696397660176) (lf 1499191) (lf 1499191)) (node (lf 62128917192721) (lf 1144014369366736950) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194319) (lf 7674647250169005228040) (lf 16175194319) (lf 16175194319))) (node (node (lf 12684796045) (lf 89619862355984) (lf 828760191729549360) (lf 12684796045)) (node (lf 7010609527555859234970) (lf 918817895189413912) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973385241) (lf 112158508318796) (lf 5973385241) (lf 5973385241)) (node (lf 136355885383892) (lf 6936741460621285212172) (lf 136355885383892) (lf 136355885383892))))) (node (node (node (node (lf 155659) (lf 66528306077753) (lf 7231925394598193938444) (lf 155659)) (node (lf 8191210140627843104918) (lf 878301993499017246) (lf 1062953972912341040) (lf 8191210140627843104918)) (node (lf 69823216705567) (lf 774706000816341022) (lf 69823216705567) (lf 69823216705567)) (node (lf 614427) (lf 1080980466318442580) (lf 614427) (lf 614427))) (node (node (lf 10268778631) (lf 3293449) (lf 765693303735009300) (lf 10268778631)) (node (lf 10994736873683535806474) (lf 1080971125435793466) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8486430125394151096454) (lf 7600896322462261133356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 950352990869733412) (lf 7852630117) (lf 7852630117))) (node (node (lf 9346855575561) (lf 3391803) (lf 127554087092272) (lf 9346855575561)) (node (lf 167133284016144) (lf 9371630615761105649680) (lf 167133284016144) (lf 167133284016144)) (node (lf 8117504253868195217548) (lf 1117005965339246644) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 1098994320172548156) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671546503) (lf 3178861) (lf 8781496945983028166692) (lf 10671546503)) (node (lf 9076626847213796245654) (lf 7822131139562495524888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990867) (lf 8855392020763685584954) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 6567680478356856487948) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1597587) (lf 17114816755) (lf 9002866868873060663308) (lf 1597587)) (node (lf 417827) (lf 1080971124496269356) (lf 8560136024794692288562) (lf 417827)) (node (lf 12819325087) (lf 8855256897381701435422) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956932425629850) (lf 1117024657305698416) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 2885902347) (lf 3326229) (lf 6936777493816350752788) (lf 2885902347)) (node (lf 33538124898317) (lf 927853686511222860) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455614601) (lf 918828888426643500) (lf 114912455614601) (lf 114912455614601)) (node (lf 9003074085041038983332) (lf 1098994318561935396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697059469) (lf 3293509) (lf 1062952876890751036) (lf 114908697059469)) (node (lf 1089973376620322978) (lf 819734300642934800) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858300559) (lf 1144050653250650164) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823949) (lf 6567707497755597504520) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7969714099905612644488) (lf 3252619) (lf 801734195516145706) (lf 7969714099905612644488)) (node (lf 16711622839) (lf 819738698689445912) (lf 16711622839) (lf 16711622839)) (node (lf 778329) (lf 8855355999663247949896) (lf 778329) (lf 778329)) (node (lf 1990771) (lf 765699906978791436) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221568645) (lf 8523735103) (lf 6936723447322287325198) (lf 13221568645)) (node (lf 1026915284114751620) (lf 10939531316) (lf 8707709980683172020280) (lf 1026915284114751620)) (node (lf 1614019) (lf 954849990743326750) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 950352989259120652) (lf 2089183) (lf 2089183))) (node (node (lf 9887797121270128132100) (lf 3260709) (lf 8707745989688981749780) (lf 9887797121270128132100)) (node (lf 103915460059277) (lf 1144027568137027662) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893214411) (lf 94566322274348) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757368004680) (lf 1071972721200316458) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10134659219) (lf 3375445) (lf 765702099828031524) (lf 10134659219)) (node (lf 64325524332597) (lf 7527172381168909221904) (lf 64325524332597) (lf 64325524332597)) (node (lf 62128917192783) (lf 927841585239539766) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143666995278) (lf 765686706665242632) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12550627467) (lf 3441023) (lf 9002839863767970807850) (lf 12550627467)) (node (lf 105016045559987) (lf 7822257240352062128152) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728663) (lf 9372026963314640552008) (lf 1728663) (lf 1728663)) (node (lf 68727329169461) (lf 6936714439023520940044) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13355786375) (lf 8389533793) (lf 87970862727188) (lf 13355786375)) (node (lf 15637880999) (lf 900827140072210486) (lf 8781587031169715273788) (lf 15637880999)) (node (lf 125908377247941) (lf 927836086473228332) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 1044957719029415956) (lf 1876131) (lf 1876131))) (node (node (lf 43432789794827) (lf 3326257) (lf 91270202916902) (lf 43432789794827)) (node (lf 16040583339) (lf 131954482577520) (lf 16040583339) (lf 16040583339)) (node (lf 100344827939109294114897932) (lf 1116994970222805044) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712016073) (lf 1099000916571226162) (lf 16712016073) (lf 16712016073))) (node (node (lf 10268876933) (lf 3375457) (lf 6789203550022498926628) (lf 10268876933)) (node (lf 34638441930775) (lf 9150539902853831098384) (lf 34638441930775) (lf 34638441930775)) (node (lf 114912858316945) (lf 1116992771468492854) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718439) (lf 6936804508817045258248) (lf 17114718439) (lf 17114718439))) (node (node (lf 846764701211852940) (lf 774708756306296856) (lf 1044932977064558640) (lf 846764701211852940)) (node (lf 9224218816401005428890) (lf 9371873814539030609944) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901705) (lf 9372026965513663807564) (lf 8120901705) (lf 8120901705)) (node (lf 7986896951) (lf 8707628891700623392780) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 1138821) (lf 136905775554793) (lf 6936804511016068513804) (lf 1138821)) (node (lf 10805829777) (lf 1116999920575774750) (lf 1062977062656868400) (lf 10805829777)) (node (lf 12819325111) (lf 774706003769131038) (lf 12819325111) (lf 12819325111)) (node (lf 1810643) (lf 9150666041026793046100) (lf 1810643) (lf 1810643))) (node (node (lf 9731907717) (lf 3244301) (lf 7231889370199221420052) (lf 9731907717)) (node (lf 15772000427) (lf 107214866972730) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 9150422824656682041388) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 950357388916310052) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898505) (lf 3195197) (lf 828760198708920370) (lf 44531361898505)) (node (lf 63225610018867) (lf 711647914283483152) (lf 63225610018867) (lf 63225610018867)) (node (lf 8707854109071898083468) (lf 1080980466318344244) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930605) (lf 720652915320127496) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 31337759285257) (lf 3342701) (lf 9003074047650059616292) (lf 31337759285257)) (node (lf 31339772813337) (lf 9371657641756916432920) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726248130400632900) (lf 1080966172667281466) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161841) (lf 720657313635139596) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1409359877) (lf 16846250171) (lf 6936642382528994508814) (lf 1409359877)) (node (lf 1466531) (lf 107213927448620) (lf 8707718984583891894322) (lf 1466531)) (node (lf 12819341497) (lf 837756398552432670) (lf 12819341497) (lf 12819341497)) (node (lf 8389402717) (lf 1004384089891045384) (lf 8389402717) (lf 8389402717))) (node (node (lf 13624254603) (lf 3473689) (lf 6936804515414115024916) (lf 13624254603)) (node (lf 26941055082509) (lf 1080976073842098252) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 927836087681400876) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 1004406082137194534) (lf 7047274535) (lf 7047274535))) (node (node (lf 88520417976457) (lf 3342663) (lf 1044939577892864062) (lf 88520417976457)) (node (lf 33538930286643) (lf 1080943082922737680) (lf 33538930286643) (lf 33538930286643)) (node (lf 8191291231262545068174) (lf 9150422830154240180278) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218402152652) (lf 738678308946083848) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7969822190145161560200) (lf 3449251) (lf 882798990016774186) (lf 7969822190145161560200)) (node (lf 16711622809) (lf 83569326587928) (lf 16711622809) (lf 16711622809)) (node (lf 679959) (lf 9150512912042392404040) (lf 679959) (lf 679959)) (node (lf 16846332147) (lf 846764700271607820) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 11074183301) (lf 1148555360443547838) (lf 8560090969007209201678) (lf 11074183301)) (node (lf 1324114369164140578) (lf 131954482479156) (lf 9002947957855609290808) (lf 1324114369164140578)) (node (lf 46734412161093) (lf 86869740879902) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 1004403881369075724) (lf 843877) (lf 843877))) (node (node (lf 13758472331) (lf 3211559) (lf 90170691289124) (lf 13758472331)) (node (lf 130304812884133) (lf 1117009268907638868) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893197963) (lf 9372026947921477763116) (lf 13893197963) (lf 13893197963)) (node (lf 16175145191) (lf 103359663538224) (lf 16175145191) (lf 16175145191))) (node (node (lf 12013756563) (lf 3490133) (lf 7010528450110397169700) (lf 12013756563)) (node (lf 33538661720085) (lf 900799098633388048) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843418185) (lf 9371873831031705026614) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 8707628889501600137224) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403094669) (lf 89619861766160) (lf 8707709972986590625834) (lf 10403094669)) (node (lf 138001394393267) (lf 837753101896597528) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023623) (lf 8855365009061525962828) (lf 2023623) (lf 2023623)) (node (lf 112434676557187076642734132) (lf 8560027917512914272268) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 1122313) (lf 3195139) (lf 855771900063236116) (lf 1122313)) (node (lf 15637717129) (lf 1080971125167358006) (lf 9003056046445689634876) (lf 15637717129)) (node (lf 8412634141899923931268) (lf 94566321913900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 122606956314666) (lf 1990891) (lf 1990891))) (node (node (lf 9731956875) (lf 3391797) (lf 828755800662409258) (lf 9731956875)) (node (lf 16040386703) (lf 136347764326467) (lf 16040386703) (lf 16040386703)) (node (lf 112713566560397) (lf 1080973869248479284) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742795) (lf 1099000916973879352) (lf 7315742795) (lf 7315742795))) (node (node (lf 954846693886673028) (lf 3514795) (lf 8560090981101837107236) (lf 954846693886673028)) (node (lf 93694038668630720082395158) (lf 1116971880478933008) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178579145) (lf 9150485882748046737466) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 7674692286165279014920) (lf 1974385) (lf 1974385))) (node (node (lf 990895282450497676) (lf 89620398997528) (lf 855785088431358000) (lf 990895282450497676)) (node (lf 68723570860077) (lf 954846692208443416) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711885013) (lf 9150539936938691559502) (lf 16711885013) (lf 16711885013)) (node (lf 17114800375) (lf 828739301008605196) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 1138823) (lf 1121531563521802424) (lf 7010609501709550452748) (lf 1138823)) (node (lf 10805829777) (lf 1144021518340046878) (lf 1099008059235991600) (lf 10805829777)) (node (lf 1564855) (lf 9371720695450234617886) (lf 1564855) (lf 1564855)) (node (lf 1827019) (lf 9372062998708729348180) (lf 1827019) (lf 1827019))) (node (node (lf 13490069641) (lf 3375377) (lf 801722100888240148) (lf 13490069641)) (node (lf 1417261) (lf 927851487487967304) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 7600959372857044434988) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 846766895469658148) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398541) (lf 3211583) (lf 1098976176351641650) (lf 44533509398541)) (node (lf 63225878470707) (lf 6862963493724590800912) (lf 63225878470707) (lf 63225878470707)) (node (lf 61028331806735) (lf 131948912312372) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630630988) (lf 6936606350433440595976) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 84628054252196339615170568) (lf 3285391) (lf 1098969576328527910) (lf 84628054252196339615170568)) (node (lf 1405154423445291032) (lf 7379472332187444281368) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 134704738771141) (lf 9150666026733141884986) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107217) (lf 6567707499954620760076) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 2483134469) (lf 8389566573) (lf 87970460073998) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 107214597963828) (lf 8707746006181656166450) (lf 10773132750418740527108)) (node (lf 104466222612640) (lf 9371783745845017919518) (lf 104466222612640) (lf 104466222612640)) (node (lf 14832804045) (lf 1004406080123928584) (lf 14832804045) (lf 14832804045))) (node (node (lf 11476885643) (lf 3408159) (lf 8707691946493453205524) (lf 11476885643)) (node (lf 59926672416781) (lf 1144026468625399884) (lf 59926672416781) (lf 59926672416781)) (node (lf 7969930299079227113608) (lf 9371873825534146887724) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 950360687853895722) (lf 15638257831) (lf 15638257831))) (node (node (lf 720655664502898824) (lf 3440973) (lf 1062957274937262148) (lf 720655664502898824)) (node (lf 33538661834789) (lf 7527091316375616405520) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712209) (lf 8855337975369133785142) (lf 1712209) (lf 1712209)) (node (lf 1067481769849749676) (lf 846764700003172360) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3959676955) (lf 3219847) (lf 1098971775351783466) (lf 3959676955)) (node (lf 34638710399019) (lf 1143997876691959832) (lf 34638710399019) (lf 34638710399019)) (node (lf 103367511432038938879508502) (lf 954873080487510088) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315699) (lf 1062937482385784844) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1006706695) (lf 8523849849) (lf 7674692289463813898254) (lf 1006706695)) (node (lf 1499303) (lf 136352529055796) (lf 9002866895261339729980) (lf 1499303)) (node (lf 97926090784102505085681668) (lf 9372026940224896368670) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942183) (lf 950352989393338382) (lf 942183) (lf 942183))) (node (node (lf 11610988677) (lf 3326247) (lf 855774099891798052) (lf 11610988677)) (node (lf 1062952877763674276) (lf 131952334995552) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551710789) (lf 837769590141796404) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388489) (lf 129756532932656) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46732801122323) (lf 3424599) (lf 801730896981262372) (lf 46732801122323)) (node (lf 93091568025198314593337380) (lf 8855355968876922372112) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843418129) (lf 954863184882860086) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192058063) (lf 936823494652854280) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12684894357) (lf 878304191582781456) (lf 8707746001783609655338) (lf 12684894357)) (node (lf 105015911211163) (lf 900803496679899160) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 954875279510765644) (lf 1777753) (lf 1777753)) (node (lf 136355885498596) (lf 6936723446222775697420) (lf 136355885498596) (lf 136355885498596)))) (node (node (node (lf 40133852274697) (lf 3293443) (lf 738671705970737172) (lf 40133852274697)) (node (lf 127554490237064) (lf 107214598537270) (lf 9003074061943710777406) (lf 127554490237064)) (node (lf 5302198343) (lf 7600878308063751618604) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 122607895838776) (lf 1990819) (lf 1990819))) (node (node (lf 13892722831) (lf 3359031) (lf 1062942981286101034) (lf 13892722831)) (node (lf 130853293572238) (lf 139648916504700) (lf 130853293572238) (lf 130853293572238)) (node (lf 130306960662733) (lf 954875276826345524) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846266603) (lf 1004417078730031164) (lf 16846266603) (lf 16846266603))) (node (node (lf 3691241495) (lf 3228003) (lf 7674674287159932289060) (lf 3691241495)) (node (lf 101717107957927) (lf 1080943083728535568) (lf 101717107957927) (lf 101717107957927)) (node (lf 941365585509941392) (lf 918836585008037946) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 62129856946225) (lf 9002857859474782650376) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10551960982613777399830) (lf 1116982327987077144) (lf 1098979471933243440) (lf 10551960982613777399830)) (node (lf 1423205656064114732) (lf 83571205996568) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 16711884953) (lf 113258019946574) (lf 16711884953) (lf 16711884953)) (node (lf 17114783975) (lf 936825693676109836) (lf 17114783975) (lf 17114783975)))))))
set_option maxRecDepth 524288 in
private def p40236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93c33586a10d4e1aac1998f851f0e3e2c3c783a3122f0a9c15e83ffa5b23d521d1c30911d223ac43a887911c2245c1958f5507a63ddc42383fe86571be414642919ebe0a7c9968f5505223dc413a8f85264e4c82148c291115a3ccc118832b1fa61ee47c5834f080a3dda195c291265a3d54125829f115a3ccc0a980571ebe3904721836706564c844708875112623a4483931905ae0b647bb8f23069e02a47c583090eee1f7c40283a3032a05dc2d185a1038e3e0c02080cf09ba1cdc999c6ff0e0218ba98cd32d1eaa4c84470887511d23e1c14f9318a663118c7c15321853e4c847af4291a65a3d5414f88ad1e66054c11892e1065a3e2c1b393231ee20d3c7bb82d505ae3c8c7c380a90df20a4447088e310ea21e447488d702a608c419987bf0cfa0cb402b8f5f266209ac7c2878f06114cc61b38e411c863d3412a805d00c600c479480bd01724cbe0f5862ea6473d5414f93231ebd4cb64568f3302a608c41648f77052a4b841968f8b069e0e9c7b8532b86124c7e46a89bd11d122b67af88ad1eaa4b5c14f82c9059a092c7bb8f87069a0d6c7b88f8b04ce09d43dc8f4d1f0a1adc343878f061223b443d89890d9620143ef52d784624b5c334866b0d563e2c1ad8f7707a60ccc013829ca5af08c4127801700324b5c199867705394b5e118824f00a64b5c7b8815b07a60f8c7bb835b1f164ca41d78b510c8207da97bc0531e46005c7af823105760afc7bb8f8725e30f4c97b48ad9ebe08c498f88ad259b0a941538f231f0e014c97848ad915a0d9c98f93291f160d547b882751f0a099c7a68f5f04624cac33586a70d5a093496683311f0e3e0c26e80270df21e3c273828d1e4623840728875021a23a4185532b8d6e08c412780190066014c02d83311e463e0c33b92d509ba139c39f8f86a65308c435587b9049e0064198531f9ebe0a7c125931f1ee2099c13a8f4d1f0a1adc9948f870df21a1c3c7828d11c221d44c2898f0d964a6c40287cb1f161ee43ef5329853e3d7c16c8f2325a64c9e470887511d24c963cb8308915b3d7c456829f263e3dc4991c26704ea3d347c286b704ae235c43c88e326434b4c1468f230df20b647c3531f853e0d347bb82d505ae3c8c7c380a90df20a4498ec8e110ea23a498c531b89221b4298ccf5f262f1e4c18448ada62a3dc41aa88ad1f154c567af823104ce09d47a68f850d6e095c46b887911c64b4c7918053049e1a9c7c386f9054e0a32969c0a9054a0a2a456cf5f04621aac3dc824f003a00cc029805b1e463e0c05482a505162384471887510f223a446b93151e9a09ac7c2830925a61ddc3c784dd11594c5612b86b10d724b4c3418f8909ce1bf47c3531391ae4c464df88e2a61f23c443a88a502cd4c360e383eaa6174bb4190530981520abc1fd828b25ea2452983c231049d4c1619088f310f24c0e46b8256a6033c8c029824ea5ff0e8447889bd120d4b2e11892caa5fb113c02d86ad08ed4bee33b8738a5f3113c02d86ad08f14bde381829c915b1cf47c34881910222b297ac9bd11c14bce7c392f18d4e093a977c25706464bb646b89bf11e54bae79181dd1e81145e00583248a23145c30c8510a5d34ab40fb489992da2262973c5f525cb19042d452e3912e24ae4d7892aa5c31ee419952df932628964d788cc944731b4512833b068a3dc47a4824f1ebe09d41338a231f094b7638680c105394b6e0a987b907a60cca96cc3d31eed4b5e1a6833b06aa3ddc7b38f8b07a64b4635587b9066600641274cb18d8a289412786a71f0e0bc43c787a71961288e7a686c518da1adc5118a25003200cc0298f2316424b547aa82f125a14b5605492d310ea2354470825705160d9c18a83bb065a3d9a969c893019d4b467c487850f5632c2967c87b12fe1992966c6850d4e3e1c37c878f051a1c8c47089bd131d4b2e1e792c9865a0cbc00c866b049d2c867918f2902820444590474185b61cf639e86690e814b1e116806304b14b1644f8dd7939a22f26d5cc5b16fa03b47014b518f721f8a2a5cf491eee0d5c79945458a8a375c2a585570a822d8a2a2cdab0a962d542a28b509b5736ac6d785471b6936ae2af85531b554b0e11b81c3038e0cca960cb3916de1f3c5c14dd78aca15642a68dd696b72ce45dd807f19f1152e5ad8b5f0a962d3a95ec80b25794afe03086b704b14af63c5883f1c5d4aee140827b0d421bc2953c5c30b820714060862e81f303e40e0820c896b193495344ad896a12b42ee52b9a5621dd295bc5dd0c5e1eec341883110054ad641b88350d05131e0e480308983131c2e284c0a567113c2d186a908f54ac638387050c5d4abe2fe81b2a55b070c0e280308da727144a846d18da6195c36844eb899613aa955c4d70a794aa63268487099e15ac29b52a7890e14ea952c83310b14a8e267850ca54320cc3df8332a53f068494ec8bd139a22c20dbc3b10bfe06d20d6c1b70b9206b21f4c3d9017e0a721f3c3e90c5a0f9a94dc6f90e414a6635986fb0e9d4a5e34e86f0a52b072c1075293862a0de2948c5d70b8e4a3e05084c2a51b297c52d86828c071e0c3be92728b5f16242d786030b354a2e0e0820ea51305fc0ff52879f123e1c3bf8f5e816702cc05b862ea50b19ec334928380ae093a940c22d077e0a327e9c15306613d1e11482429e433d1c01f80391e413d1e7e980351e8d) (ReplayFast.packedGroup 6 0xbbc7c4532384560db412b82550d72018c7c482f11e514c663c286ca864708bc3d893190645097614f823104ba00cc127531986d20dac7c082e71e99097614f8f5f046209747c382bf2601269e4d389bf130d4c3e98f830ea6174ccc39f425d84ba4c1679181e11e814bde2c985951f064a0e22788a98a1211ea449c59302cd141622586950b2a119212ec29f13563ccc1268f5f04620a947aa870311523e2c12793190e7e4bdc14e84dd1ece0eec1e8822f02963e0412e850502223ca417882e91f123d3435c8371260914164d58f33049a141212ec22f0012029c79482f105d23e247a686b906e24c2c12e4505829608bc06585051126164c43a87e511e21ebc19349ab84624a0a454c29f1ebe0a947aa82310e0626ac127450582ce032c45489af112d13d628284f50c5d26ae7af82a51eaa0a7c1268231002e016c97b829d1f063d9c1dd8595045e1ec40a5930f064d22ee4de88f0910f221c45d48818faa059c44089aaa5b31f5426e92d8a63b0bd47c052d98b26165423d8f82a5a3113c23d52c9889611943ea88ad925a1c4e4cf89a887471c84184829113210c6e44a8291937e23aa126c291049a0eec118871306363dc41d18f6714463e2c1aa88ac944708c4968431b8e260a4412683bb04620c6c355824f0032015c9708f331ece0d047bb8a231eaa0f0c21b8f80944708c4148824d07761aac127801925c23d9c02b8f3300a63c8c02d80171ebe0a743818f87057e288a18dcf8b06364b247b3431b84ea3e1434482671e9a1adc3898291049a08c418d831506923ccc02b824f0d4e1ab47c38f8308964b647aa86f904ae199446b89bf12f94b669428057052209341dd8231053a02d498c8b20a5931c4c148824d07760e9c39348ad9e66015c0a9824f0cd60cca393c23125911c4e148824d07763d7c118829f0e4e3d5496c8f670e263dc413382751e9a3e1435b931d1eee0b5416b8f231f0e02a437c86870f1e22b4147836711c20cbc43a87b9130a263c7c586cb0f964a6a98ec3bb077e3e041be832f065a1ee40a98f8b06b63cca389d2d91ece0a4412683bb04621c4c7c382d71eee0d341a78f331f164c560a992e08e271c9c7aa829f25b23d9c3898f7705aa3c8c05486f905224b5a96cc291053e1c9c1268f5507823ddc16a8f2301520b5c7c38f550df24b5e98e828e915b3d5413382751e9a3e1435b825726260a3a393c249053e0a441268f5f059a0b241658f871eee3c8c1fa87131ece0d044568343062a3ccc7b88f8b04ce09d496c8f4d1f0a1adc12b86870f1e237c39392d5910a265a389c291049a0eec7af823125aa054c799835b069a3e2c7b887b904ce09d41978f4d1f0a0d9c38952d5852209341dd8f5f04624b841968f8b06ce0d3c7b8826704ea3d347c287138d6e1e3c98a4317937a2352148c231045608b41178f4d1eaa3d9c1338f7105220b247bb834d069e3ccc7c58153052a4b82148c22b1e9a099c7b8822f1ece08b47aa823125ae3ccc02b8153049e19ac35583331f160f4c1a78f76849b3d7c1488f67049a3dc419b88ad07463ddc7aa829f05ae4c847c388e110ea23a418487931ebd09361488f670e26093418b82cd1ebe09d47c28f870f1e099c7a686b725aa4c569958256a60721d496652d59ebe09d47c28f870f1e099c7a686b706e23e04966887511aa0bb412c80631e514b364748308862f093438982751f0a099c7a686b705223d9c7aa932326420c5c471887911ae096400692d51f0e1a1c96652d584ce3d3413a8f850d6e09347aa932111c621e446b8259001a002400088e510f625fc470887511260a447b39323062e092412587131ebe0b5c16c8f771e460d041a18f331f164b547c192b309ba033a96ac8e911261a2c33286f306530ca406784dd0e6d0ca63bb8308849b1c4c13a8f8504ce3d3435b82911ece3d7c1189303002e0064019805300b6093402b8f231f063ccc225868b06820d247bb8f8b06523d5498a92d325aa0c5c47284dd09ce21ec7c3897f0cca1bcc39f432982963e0c345844b0d6e288c381829d0e7e1ce41e884dd0eee3e041b8825711aa235c43a8879124e261447984650d960ca42c98805265b1ebc3f14a239f063c8c7c3851109ce288a981c71304ea3e141338f4d0d6e0a447b38231049e1a1435386ad0d563e1c7c18f8b08961ec41a183491eee3ccc9668f5503ce2c82658c87b11b12c86118824f0d5a3e0c3538f871ebe3c8c28884e719622c82966c32b0df2239c4c1c665110a260a389cf5f04620a7c38992cd1ea91c4e14f82751f0a099c7a686b705223d9c7af823126321c4c7c4932d049e19a434286a70d5a1aac14e8f871f063e2c15e86f508961ec47bb866507a225f47c0887906e24c0a996c713053e09d47af8053049a3c8c15f8f870e061eac39c4713853e099c7a682911ece08c417882ef1e523e04031837104aa235446b887510f2249c4c2887711e625f4389824f0066014c02d80571e463e0c79980a70896052c009471384ea3e141338f4d0d6e0a447b38f5f0d0a1a9c35686ab1f0e3e0c7c5878f08961ec4365866506521f34389800508c94c6614f8f5f0462005c05a824f1e461a9c15f8f86874708c419d833d1e660e8c7c552d989ba139c9598f82915b08c419b833b067a3ddc7998f8b05920e8e02b86ab049d0a467af8231115a3ccc02b81530522)) (q (ReplayFast.packedGroup 6 0x196451184630d6316547c540c985021a8411880c90d62225612782f900a64bba358cf891ebe275412e8f551e9a0e7c37d851710ea23a418d4517845a2354470825900120a3a144c41f08321c9a064c39f13aa3d347aa822d04ba03247c486fb05120964004828f11c221d447485168cc3212c3a645179f1209747af831b8f120c22144c9d51eaa3e2437d822d04ba3d7c46a88d710ea21e447488e3051e02a479182d9250e0c22064c41f13aa3d541168517264203241448660819308c44ea8f55045a145c99083bb065a054c799825d1ebe0a3c37c8f8705b23c8c01e86b1060e0c6c0644893937e2252358cf5f02224c0a28bc39f13aa3d347aa88e310f2235c9639302873f3dc47a6865d0d723e241cf836d1f021984470887511d2145a330c9d51eaa08b412e828f01564c0a28bcf711e9a0e7c1b68f8116a21ae47c4825d1ebe0c2418382f91e52044479182d90f263e1a1cfcb511e9a27547aa822d04ba3d7c1cf80090152095479188d505b221d498b8f86873f2d441248f4d0d62198432e86571ee200344ea8f55045a09741268f5f0462145c1478f6711c2238c43a887911d2241c49388d704aa000402e889306120e841cf8f330eee20140ca815302ee4aec01885930922113c99848939e9a27547aa822d04ba197414788e310f2235c12a800b0002238443a8907114a145c7b382810d423dc412683a1101a20147c587b911261f8a5a8cf4d0d723e2435886610cba195c14086a11ee227547aa822d04ba09347af93390066014c02d80571e464bbc7c18f3301520be428b828f1f023d9c470836d10ea23a4483892706120e843bb88052576124423185930b2a2d447c5533985024bce3509306a5af0c2443283a0801b4ce497992d71ece0034013801713aa3d347aa822d046209d47c2824f0d6e19ac12b836706614ce600b8231001a0a04350824ea66f3e24981c2f91e514bce00680a5002e27547aa822d04ba08c497952d7801a029400b89d51eaa08b412e823125ae4bce46b887911c60a3c37c92f2a5af029428b89d51e9a3d54116825d1ebe095c963836b06e23ca47b88f8104ea0be47c28f890f0a1bec43dc28f2606238228bc9d51e9a3d54116825d049a197432f86b7051e3e1447188e504ea21e443d8f7111ae23d428b400d814a27547a68f55045a09340068f67123e238c472887910f6235c47a92d70cbe1adc7c282751ee2145e1b5851704a94b5e4ea80a5001a3d9c48f88e310f2235c470887511d23d347aa822d04ba3d7c12b92c706d60dc47948f711f0209d417c8f8512ff3e243c28308923f27547aa822d04ba4c8414783c10df23ddc16b8f86801b02944ea8f4d1eaa08b412e9337123e00347c382e30df202c41478f2911ca32c4963400d923e4cdc7bb824b014a009c4ea8f4d1eaa08b412e82311c82390c16c8f231642095c12c92c706ce0034794832d066202e41dd883507da19dc3d787b905160be47c588e51f1221ec37d897f0cca1a2434a8f851f0613d497e86ed0e6d2c864ea8f55045a09747af88d511ae21d443c88e911c64c8414783bf0df63e047c482f916423ca248fd3371eee02944ea8f4d1eaa08b412e8f5f0cba1ac435c86b7051e3e247c288e111c609d443a88791ee223a448f8309060e1ddc96b8f8705b21bf479181111e52040c17c87751f02212c1df836d08254b5e4ea8f55045a0974052865d25ad4cde05289d51eaa08b412e8f5f05ae3e1c37c828f11c221d498bc8e9262d4cd637d8f8890e721cc009532388723d021fec84107f92c86088830693ab275411893230d42093c02992ef05e20bb47c08b210eee4a1c3818738a5df3c8c12e824d1ebe3ca40a0811116352c86991826b1e9a2c847b8825d25de3d7a991c9d5164209741268f5f1f0a0a041758f890f0a4cda4eacf5f16423dc4166825d13aa0bc417482ed250e3d347c092ef86124c7c99149d59ebe2c847b882cb1e460b3412e824d1e52050408889d5060e23a443a88d525de3d3413582eb250e1e9c59b52efa646018c7c0933504b12c8612e8f5f04ce09d47a68f8504561adc99c8b2105963c8c1788f2900c6044412c88d5137a23a41834b21a6721c2497783bb04ea3e1412e8231053a005c05a8b20a67b21dc009533984ea3e147af8f890f0a4bbc1dd825d049a08c499c8c730f4e1a9c381824f002e0a7299cc2751f0a3d7c7c4878525de093416482cd05963ddc7c387a71e464ce47b383bd1f020bb4794933b8282044459b533984ea3e147af87850dea0eec13a8f850d0e09747af823107460e9c423832f0f723e2a977d2ef04ea3e147af8f890f0a093499c82cd052a1e9c676533984ea3e147af92ef1f121e1412e824d266f1eac63952ef84ea3e141338f4d0d6e08ac12e8f5f0e120bc4794806304b2235443a88e925de0c243bb878f1f0e4bfe3538738a5df3ca41268f5f05960a54791814102222cc248bc2091e810c8e115825704b20dc40318f8105da3ca212ec24d1ebe08c414f825d0cd21a8435386ab1f0a3e1c7c582bf054e0af47918f551eee02d414e83bb122e0f447b38f81045e1ec41918f7104ce3d3435b837125dd0c8e7af825d0d4e3e1c15e8f77054e3d54334829f04620afc79180b5053a0f447c089171ece0eec3558f8b0d423e14126880f06460da497f425d853e3d7c118825d1eee0aec98053358d72) (q (ReplayFast.packedGroup 6 0x1bec1df931d1f110ca67af800d1e9208a419489bd119206dc7bb87d50a960e0c121454b801a3d2434b8f8b0f72152a3eac237001a3d2414f82b705420ae47918f551f0e02d4978454b801a3d24342868d110a3e12256c00d1e920e0e0218381807e3ccc0f38f22836f08dc0068f4904520fc415a83fd1f161ee41c083831f0e1a4c12082430a9600cc023803f1fa6054c7c18f230d52168c0bb87e303ba06da1c1c2370f720e040068f490452390472186a30e4a08fc121854b0d321a347e98f831f0a0e0c22780590b4612b423c47258d4600347a48033008e010c01f8f831e663c8c22785a311510ff6114869706b20902194cf4d1ebe0ff419443ff8dea1c821fec8e111aa00347a4822906ce23cc12a865d0d7200240318f891e520ffc14783fc87ff00347a482a107fb0bc47aa43299e9a3d7c11b800d1e920ca419683310f723e2c1ff800d1e921a5c1dd822908f63d541e98f7706b2090446689af12320ff223dc8e111aa0a34145865d00120962194c8e11e9a3d7c11b800d1e9208a40138019005e05240ab815502a63ccc0218329123e0cbc33586770f5e1efc3de87b91f161a5c1ae8245119a233c4d7899f132622ac4d48989122a0a743928f7705a23e1c23d883f0fa911ee0068f490d2e390472185930b2a3e0c23c847b095a13747c2878f0e451c960068f4906ba1a5c4d68f87108e4b6439249ad801a3d241ae80431c82390c0b385930b2a3e0c27a847a922b00347a4804304520d7434b8245119e267c45588e111aa3d7c7aa8517051a0a3c35c8009015202ac7c482551e463ca448a89ad05be4bdc0b349ad801a3d24021822906ba1a5c12288cd135e264c16d8f870f2620fc94d49159c860be47c083bf08163ddc48a8c0e931300347a4829f05420a747aa491f801a3d2448f83ff856a0a841ff491f877600347a48f33008608a41468f5507a63ddc2a58917047d0ca60068f4902a63ccc02188e111aa3d347af82290cb2197412b82590012018c79483290776241c7aa83d31eee152c15a8245122f23344d7891907f5241e11482a105150ca60a98f3302aa055c0138f5f046e0cbc33587bf0f7a1ee47c5890706523e1a48ac43d041d0ca60068f4906ba00347a480430452196412288cd135e225c46589bf11d61bcc72183291eaa1bec1508f8905160be47c083bf081610347bb843d10ae083c6154329801a3d24021829d05a60a7c1948f22920f1be437a8f5505e23e22479c00d1e9208a41b3837f04ae3d321c0c38102aa0cc244ac6931e8d221640c87de90f717d42ee4879845208fa43ac26f1ee120962d187e6870f1a347a3425d80b24aca064c233001a3d247bb854b067e0d647b38f8b06fe1ee47e9400d9ebe09744ea8f55045a00341358f85019220947bb83871f020efc99088e110ea23a418483070f0a1e3c7c48f8705b23c8c08883a185ee3ca21c3cf5f001a20947bb80c904d63e144ea8f55045a097411888791e460b647c386f90f1e1a1c1d18309108e23a47c5887511c20e849908f6707760e1c3dc832e90f33d7c006826b1f0a27547aa825d01524c9c00689d51eaa08b412e828f0df60bd47c44825819200341358f8513aa3d54116825d1ebe0b5c16a8f871e461be43c780a910f5093e20282e2819300344ea8f550462032437c86fb1f0e3e24353824f00a60bdc977481d910a26b2126c81d0b8e2092064c00d04ce3dc47af80c91f0227547aa826b1f0a08b412e824d04be319c1b48f670e4e0eec993828c819303249918f7680230a3c00886648d6323b41cfc9af1311073e0e781cd006103261f889d51eaa097412680c91ece0f04634828988320f9a064c00d13aa3d54116825d049a0a247c083bf051a097c470932910ea3e2c48a83fc801b09744ea8f551e9a032413a8f850d6e003428b887511d24c947af400d849a0324006839f04ba09d47c283b5074e31d4994880b1f150e7e4ea8f550df63e2437c8f871e9a032413a8f850d6e0b5c16c8f771e4602a41cf8f8105f23ca459092c6873f27547aa822d049a0efc984400d9e9a032413a8f850d6e27547aa822d1ece0e7c471887911ae095c96383711e523e044798f671e9a27547aa822d019209d47c286b7073e238c43c88d704ae0dc47c092c71e52096402e899b11c221d4474800d04ba3d7c17c8f890f0a0c2c3a7810d0a32245c085439f9e9a032413a8f850d6e27547aa822d04ba093411883a1073e0f041e18f771f02241c46a8875114a22541478003001e02a4791805303ce093c79986ad0d56059c3588f82912b27547aa82310df21bec7c38f890d4e2252483cf4d019209d47c286b713aa3d54116825d04b24b1c0048f29051e23ce17c9334873f08b4146828b0cc60024007825925da0c9a064c9d51e9a3d541168f7105021a841cf80c91ece0dac12b88d710f2238c47983a113aa3d54116825d049a08c44d58f3302960c94331828f01524c021d0c9d51eaa08b4990891f078202a47bb82d51e4503261cf8f7113aa3d347aa822d04ba03247c0836d04ae235c43c88e307424c841df8f7705aa0b5c7918f8701521be414743a19ee23d340648f8106da09347af89d51eaa08b41cf825711aa21d448383a1100a097447483090eee235c43c88e3124e0a0435082311442093c17e803300a6016c02b86bd1e463e0c79992bb01524b4c248828f0776) (ReplayFast.packedGroup 6 0x8a411f88c9137a2354478825500160c82002c3191ebe0a2c7c080111ece00347a48229000a3ca40648f4d05ee0ba47c48f550df60a3447189bf11d61e2418640c986e20c1c47689af095a0c6a002cf5f05163e040088f67001a3d2411480051e9a0dc40318307263e0952002c0c9000a3dc216dc6a9104903267af80111ece00347a4833905b500160088f67001a3d2400283450a960322002c3191ebe0a2c7c080111ece00347a480051f120bac7aa80ab120e238c4df88eb065500161148789109e0c3447688e9135e26f446688f513320ff41238005064e198c32f874c87fb195c32c874c86570c1c7af4323887a3d0218ccf5f00223d9c18c83231e4600347a4803f056e08a41958243047e1a3419c88751f090cae7af828b1f0200447b383c31eaa0c641748f2906463c8c08880a7001a3d2401f82b705d63e241de8f77119623344df89af11d6225c18580cd0eee4a1c3c284dd0e060b447c2869b0e750c8e1458f8100223d9c1e18f5506320bac11a83bb1ebe00347a483831f0e4a1c15c88851ebe00347a4828b1f0200447b383c31eaa08d41dd83831f0e0ae434983bd1eee08a4121804313590c661458f8100223d9c1e18f55046a0ef47bb83bb1ebe00347a482291e9a0dc418c8f2905e23e2435c825711aa26f44c788c906563c8c1c187251f0e1bcc34982b906450cae0068f4900223d9c11482b7007e0ff411f82431ee20d141a386850d321a34799832b1f150c667af800d1e923d340088f6705163e041b883bd1eee0f0c7aa83bb0452039c031830304aa1c2446a88d7137a26fc46488770a2e08fc18c87251e4600fc05382430cb6004a392c235016a0b3c14e4517846a00347a482b7131202d479144ad8cae08a446c825688f70a7c39c43fd80223d9c0068f49067208fa1d0c8d9109e26bc4ce874c851700447b3800d1e9208a41458f4d05ce0bd41798f5f1eaa3e2479482a10df62d4447288e7135e248c4668997047e0d141a383391e663e2c7b883230d0a1a64346832b9f063e142d188190fcd0c8e0088f67001a3d2411f83471f160d147998229048600cc02387251f063e1c94392b309ba1c8a18dc229119a2364121800104a90a2e14583231eed0a2e18d8f5500223d9c0068f49067e0aa4145432380223d9c0068f4906460a2c1a2854a85170c6c1458f5486470c6c7aa800d1e920a847af431b80223d9c0068f49046a0bbc7af8f890d720c8c46a89bd11920c6c15b82b505723c8c7bb8f8707a20e0a18dc0111ece00347a4823f067e0ce47bb84371ee10a2e11f88c9137a00347a4851713524cda008c011001a09ec7af828b253600347a4823704520cac7aa82e905d63ca418d8f2307063e1c943869305720c24148824086370a2c94d800d1e920c6c7af43838e0602d4169829c86573d7c145929b001a3d24150823f1192232c4de89bf11c223ac184830706560bdc794838302224c147bb432b9ebe1e247c4431b856e044416dc23f060e0a4614888ca851700447b8800d1e923d7c1dd828b1eaa0f4c7bb834b056a245c1fe428b9ebe0eec0068f4904520a8418d82db1eee0ff446489bd11c211ec1458f4d01560e8216dcf5f001a3d2415083bb0452390472183d707aa0b6c11f88c9119626f44df88e111d64b4c19583091e463e1c3bb87d50e810b6e7af800d1e920a840088f7104523904721835106a63ccc7c584ad2576090c46489bd11c24b4c195828d1e463e1c37987d505b64bb6351873ea57700347a48e411c864aea18dcf5f001a3d2415083bb04523e2437d828d11c626fc475831a87fb00447b8800d1e920d2c1fe52d9817e18ba95dc6990d263e0c7c3805909ea4aca11fc00d1e9208a41fe823f095a3dda94dc0111ee200347a4835106a63ccc7c59281846e4c5228bc6fb0a2d2d4637d8a20964308dc19643fd801a3d2411483fc9353018c1148b2104b2195c32e824113522882590c22911aa235c4de89bf1192238c120865914410ff612083fd047e1a4c7c587251f0d246e4cf891a944302ac14745178d72145a4eac1770c8207d24d6c1e71e6526a697a88c8925f08dc3dc8330923f08dc3df8330923325b449749158d361cda479c317119122a633586770e7d1f5627c850b0c5d152e79981df1e810ffe27b862e87031de41ff4329891200c20dbc44b0b2a118a008cf5f001a3d24114832906fe1f541dd88a91eaa0a840db8f7704de152c7c288f30f5e1ee47c58381119226f4470897b120e004405583a11f110e060068f49045209041c0824291e700347a482a1046e08a47e988f31e663e2402182f704863ca446480ab137a238414548a99ebe0ca43ea800d1e920bac1e98f891eee0ad43c488a891e708dc0068f4904520a8437d828d11ca26bc466824300863f4c799438186ba0e021c1c0ab07051f567af832906fe08dc0068f49045209bc7c287d51eaa0a84197832d0f72054c7c58f3300860d7411f88cb137e23ac99240118df61acc00841b7801a3d2415081b7119226f4470838301563ca417b82f31f123e0437d92808fab3e147af83290faa0dfc0068f4905d60ba47c4878511e63ddc15a88a891e73e147af8f890f0a3ca411b800d1e920cbc19686770f72054c14e8f8b1e660b44167835d0f4e4cec79148a9836e2216465829106111f561bf8237004e0cb21c1c00d1e920ad4114828f120e)))) (q (q (ReplayFast.packedGroup 6 0x229a465c9bf119525ee4df89909283268c4a048a1934622824aec9b712b925864db89b491f326dc47c47b3938a1eca4afc9c512bd24f64e2893c91ef271447b4923939a2582486c9cd1219220e491888292db248c4d0496b92462632498c923126124d64b68934911f25b44474921933e2482485c99f121522ae4cf88aa8ccb26f43324485937a1212439c9bd10e525a64de8998913b26f444e47b3934a1eca332c97b0cc9259e4c0866492cb25f4332461392d6184a4b1c9690c2525864b2861292bf259c30945bf92c216fa4aec95f0b7d24de4b185be926725742df44859266121249ac9350909220e49b84848027220c009487d90fa004a9b3c6b704b708ac12d536582fe07fe32581fea6c717b432ac6450ca94d8601383328b4b17d431f85a4a673070410ac215030a083a970c5ff267122f610c88bc865b08dc196431b8b160c6a282c0450a092d461168b5081f3194407c52ab846e4b82952c64f25494a8632692aa9ecf08dc9504473889e11ca23cc44f08f10fa611a83e882b316440ac45ad8b1616b22d3c58b0b4d16ae2c585aa89b7114c26d4475889e11d223bc44f08ed14de3268536891f1144247429d846a0a7229cc64d0a7114d632685348a77193429d453d8c9a14f242ec64f10b92156327885490b3193c42c4f49801a3d22008c0111ecd0cce11b8332866b08dc19a4331846e0cc2197c237065d3f4e11b8fd284271944109528b8ca24a2a107c651041d0846328821090af193c42b485b8c9e216a7c5c2191f151f063fe87c0870708d41c152dd846a4b729afc031119a060c0d7535d81ba07d29adc63310e94d6632180dd03e14d5e0fe860f0a4d15ce243857309894d560108176a6a705f4191c5ed0c8a06847918322a66b058499a53518c8203640ba81f0a69f19040f981f502ea05b49a6c0d300614d2e1aa835d22f94d2603b84aaa68f243c45f40f58ca203d29a2c17d10e94d0e3628822928727244bb8942a6831f0c126533f8c9605ec0ff533b916a068249dc9b712754ce63fd83b110454cde06184ec8b3316242cc53358f9a21d2998c7fb0762207a993c7f7103d21fe009896d10fd4c9634d8682a64705ec0ce52898c961044944428b8c9e0a2a720c4871c81255e2ec81ae928b25dc4ab48a3924a228a0d1c9cd128906660d185b303314c8632793208b4b162c2d243198b160c62990c76510b14c762e485db103d4c5e3fc86d510354c562ee881b0dd2123a984c64f0fee215a982c5d90bae0e32981c4cf0c5d0e2e07081f687130e242ed838aa60305ec43a52f78c3618741f54095812a022c01852e78b164b9a978c37925df0f24480890f938a243a975c58908ae165a972c04901c923fe4e688fe91b3190446c52d78ed64b4a4adc9cd12b616fa969c7fd0ffe1a0a95dc2190c9e22f421485db10ad4ace2c592e49293268c4a4529b80fe068294ac5d709854a4e3f6839925253d56214865110663d5442b5287882e100c21f4f8b838206427c4c58f0c5d3e1e08080309f0b15d429d4f838ff6207a7c0c5bb03353dc603f819a9e9b19447a64f5f8bd2158c32a4f558ba6176c7a6c41b25293d063a18300918f24944634f3391820de4481c9b712053ca60ce8f2392e622d64db88b49c871fe43fa86829c831d8c29a49cb8c9e10a4107862d10ad270e0be840b138522f63278429251507260e488bc938717b432281bf12a207fa4d6c831105e1a0a3e0c58f105e1f024d4c6450aaa19522d4c58b0c7e16a24cbc58b0b51262632181f68b4b119c2d2456f81ba190c2b784cf0a1d25fe34d873892eb162c2d2495392ee25d2196c1530659254694e819c923b193c21a876510b5245e3b5876f0d05242641189078d3a1f9247ac7570eba1a0a210c5ff036108361cb8378839327344b741918ca210840c8820e81f3063c07c40f5839203d410648758bce162443a48f18ff623962fd86e91045238e4e689ca91c303d406c803091b305c40f9442d83420d340cd428b885a0a2a46ac1bf1056192c0bf831508160f2448789c5117e07fa466c16f02d600c2462c9c5138522e618a836090ef26dc4a948758b360674412c951138a22ca3a0c8330fee198e327841d10ad196e07681268a97162c3ed92b10d05145e4bb88c4895b0624400838c865717dc40f43238bda1952121c04704850c6e2fa86410b4d0c6631f84670b4d0a3604188d5137a2222145c8331002215a11fc68910161b2a064c92f0f7200bc341400f8cee19ec0ab8332800b00447b3800d1e9208a47208e431ebe0c64002829f05420ae415b82b51eaa3e1c7918f77046a1c0c1c183e907b61f540f38f3300860d140a5800f048a23244de88f1064e1ec49768f8a801f390c7208f5f001a3d2400282b91f0e0a847aa82b51eee0a7c11a870307d20adc791838307b61f54342873e800b0c647af80111ece00347a48229000a0c6c0648f4d047e23244de88e111e20a2c193800f0296241c1918f3285170c6c7af800d1e920a2c7c2823f119626fc47588c9137a23840648f4d063208a4331828d1eaa0bac4bf43239eaa0ba4794811125d50c864bb88b885170c6c18c8f5f05163e040088f6706423dc41b4823f1192232c4de89bf123a242447592d708250c8618d80c904de3d3218dc0111ece00347a483391ee20cfc1918f76819300347a480111ece0a2c7c083710632) (q (ReplayFast.packedGroup 6 0x32046488637163a4eea58dc17b044a2c6c58f8c8918fa01fc9ce8c66963f05ec3a087f7163e51949dd88bf11821b4c45a945518e2158c6354b1f82f62c7c9dd88bf1182375c36988b512de515463894698c661952a33c7630a6951966468563192531ee3198924963f323464c8c930c7624944b78dd7034631ea58ecdd712de249258dc74116562c7458f93bb117e1b4c9cd8b1aa8c71d8c42d54618bf61fdca29c3b5285d50de1da88e4a83b05846384601a83a507c3008ba51982333c5928ca3043201fc60b817b28334e7463849098756200448493268c035074a0f94530b8e1804a0c886f10d218cc5d58ca919ba158410c82250e82195460e8b2b12de375c0d1943718f5517e43193bb175a1d045ce4c7f9952218c6554c7b82f64e3ca2f8c7b18fe06fc99f840928b5517e9dd8c8f28bb109ca2dc77310b5514ea0e941f283221bc434941b0c6632a466e856104321d0432a9453183a32644b78c891bae4eea4f8c6bd135927be4f889ef0fee1d045ce93bb1736108ca2cc3ab28af215c42d9327104620c441786bd0d3a1a0aa2ac1612736066c03f8ca8a8a7108c40083ab1046207c42b869d28a320bc3f2544f935a2152a25c40b037e25bc6eb9364a83b50742fd944b289b333c4358ccca89750742fd941b90e2506aa24d42b190e325c0df840b267d2ca6595886d1651511e0bd8161072e067443a9445916218246eb9288a8871a9ca20c053260d50fe12f827c8dbb1b7437386829107220c009543d8d4650e637e8682a83b5074a1c8ccf146a28dc438886919b233743fb88230db21b8c4d6943b884e215aa1cc86f10d621846668cd10fee50baa1bc17b08462004145885b193206fc0fe80ed0ee632f2a1ac773060550ce3738469097950c641983eaa77303b49dc8528a85f1bbc411542d837e07f2091c12303fa030c0dc81f6a857086460d4c1184323042a14c219183d509e07681fca84b190c3175423884626b442b53a9837e4ea2a10c22516592c0e1128b02965308945944b1d844a2c72588c22504322c42a0fd41f174617b4660541f8bce17845d2541da83a21c44358cce964b0894592541d876a3334a0dc86f19b15066663886f1981505e49888d29647089459147698eda1da434154158d4a11daa09c7ed073220524a0c0ed26e113be2cb894109dd504631c84eb1282165aa07c82b1245503638884550a294ef69de81fca8171a7494b94098ce61f7aa03c7cb24e150162698514a807035c0f854018f6e1f7a9ffc83310b94ff69d381f6a7f706240da53f9890e14d29fbc187035d4fd6047818727914fce110809d03594fc62e385db035d4fbe02a8474a7db17fc1dc93df27d7176c0d853e98c56144a9f3c6a908f14f960768200a7c711fc4df53e18fee4f7e2ff86eb0772208a9eec6eb077209329edc4790d4a144a9ecc101020a00c29ebc643255a07ca9c7c47f271d4a8e2b692a2a7ab261436553d3839219529e8c09b035903d60c280f501f223329e7c7f710a94f3604d81b4a7971b9434153c98bfe0ee40d953c78d5a4b429e2c55d0ca94f0e2ed81b4a77f4efc2cd53c18b324efe36989710ca94ef62dd8526a777102c0df9364a6bf061c9af53b98c1e07f29dbc4870b054ed637e873aa76701b413e53b18bae14f29d7c6eb04994eb623389a4a7573ca432a53a9881e4cfa9d3c05508ed4e963df8fd2a74705ec076819b26fb22d49be53a18bb6083a9cfc47f01da4e7c9be4f5f9ebe166a9cfc93b09514e760b08f5f27353e0625584a90b2a3e0237bc6f710fd4e6e31d81610f9e166a99dd33b26f94e663148514a72f1fec411446b8bea1f6c2358974a72b1bbc3728476a72701a4051539182f64e3e0768998a71b20cc42b538b90ae21542048743040614a49c4c949118520964128198a70f0a641f640b3816603929c2c683270713543ac8534a70325ec4c3537f8096028a9bac0d726e94df6460894713314dee9698854a6f30124072801f014514ce958853309b54dde0be839703414dd6269850ea6e705f41cd81a0a6e311fc293536f8d9625944c3536d809e11d24d1c9a301454dae351873892ab015496886a50f5915ce04f85fb0dde15ca4a0c94112a94da6128827ea6af03640fc534b831600c27a4c6a908ed004600883391e911f9e26785348fc31f9c33587e0a67b3d1c148831092cf183c293487f90fe259a964c80110ad3e1634f84769ebf20940cd4e4184be0c0a510c25f07212736384829c938b016c3569306937f132c29249bd8bae208a4dbc05908ed26d6278862e935f1bbc26049a5890e12f24d1c04b009e169a4d0c06f0bb9267e23789748b57015c2d5454b8fb2152a4ccc64726ad264634a92c8819308dc064498d86b64d2a4c0c5711c8125de3268f84924b19147af42438d32090a1c0c68707010c961158a208403192c100425584560952117c22f06490c9e117832684b308ac12c42578456095a147c22d051d0a4e116829288c3112c23044638896118a22fc44b08bd119622584648b3b16242ce424184520902123c229048d149e32385268b3716242cd45978b12165a102c64b040907f632581fc8407192c10148518c922142295c6470a55149632385248a53191c29442458452091247ec92511f9258e4bb8962926f25dc49b488d935e22324b2c9bf12c925f64df933c925326fc49448a7937e) (ReplayFast.packedGroup 6 0x5f43e6935aa23344641a1941ea8db1a9c16c9306a8d705f49ad5421a266508488f545f9c6a10446305455978e3574a248d6ea88f115c2cc4af7860a0fe49064af38f9a2cea441c7eb0fda359a0a6c3b308060ed41d38395083251941128219029a20cc65388570f7a3f4a324c7b91fa5053620181c702b6220ca15814d268a00cc70e8d6f1c6a30247148b8302ee16240be87f10c92179c434807d02a60674717832307d622c429f85510c52256c704847d0ece14d2441d46d28de220ca23944c910738743198e28829b50ac9a28e1d1ade2bcc71a8c0915ee31847148b830b1205f43f886490bce10440ce88b1116a375c47f895b12e64cfc101837906f6019c35d8925029a06f40768882a857517ca15886328d634829a2d44d268a219ca2a53459c262ffc9a28d64a8df38843198e2ca8db18dc31d8e1110be3852a35ce1117fa30546b154658832100c222545f90be21b470a8d251ace3054600542ba85634baa2ace211ae630349a2c7cd2689511e4338e1317fe359462b85e50f9a511aa26cd2310ce34c2a24c63b0f9e305443a8c3182f630c2a15ce1f181635c4a14c63b1829508619f90eaa83f0d6486c5119a2320d1c86e541d8832506614a83ec9ebf1f845fa87cf1ebd4c4610781f5031624de0288176879b251447d436382fa16242f988672832166c2ce86091b36112c32487ed072a0c5420693112472240448288ff120610dc47b890f0f6624dc4d889cf24660d8c1e6881510a20fcc11486990df61ad4121898311a550660be894f11fe366c988c40d25254bfe2f3939b12b223f497f88b91b4e218c6cc48b987ea22e297fcd7110c6358a7afcbbb1ebe30227c6ce1d1c3e218c7084f8399ca1f246734f5f97aa0fd46058bc7081a0c5466dd239086e48ca664d31111d532ee7c68f25023640fa65bc4870ae21312653c1c72861328e2368175063523c61d588f099430724a344c9f882e26e2648c5fb0dd212f260ac17d0f9e3052647c57b0281323600b80a299030eac7c14c7f8736333263ec70325fd31cea0d944c98df1d9c3d54c69a71214aa60ac39710e9304e0ce8f2328d1303e2b687a8974722d40cd4ba1883e11025cfc19b085a06845cec33b07912ca60ce837911fe22c2593c767164b15b429c4b1d88a618ba484c909164927be4f78baa8a430c842908b1d164b333c591ccd110be333258ec3210a4224263008cdd10ce3362300c86d10c6336a190c5210c020c84400842312122c0c66549099002108c4848b0319a92426400842312122c0e3b2885a93730e9c220432186422e945d5886d17510c8610c8321182e3074436942a8643507c325817b164e2c0c6608b25199e320c6518ccd0b1218ec1cd87ed00fe1f240d088b111660c844ad86d31372165c249c49310292c0e593817b283e2c0c6638b23198a3284640863717392c0e0bd82250c662c0c5948b1b163a32a46448cd9173b158c03f839b06452c7658e856310da329a593c17b283e2c9c6608ccf1906333431d839b0f92507443a401392d6004a593cb27198e21b46624b278c9e08945818b2916362c9c64c8c892776375c4b794690aba154465a8cbd1737133c4c04b27963a14fc2a88b26971310242204b278dda1eac3b1886d19752c76a34896f1bae21b4a244b1b883a2c463b292a496073354484c86d19a5148610c941f0c0214845d18ba517562c0c5d38b89121227be4318bac921318cc3fb8741173a06fc415890928be27bc5cd85fb08462e7c42d8563124a1d0c3b1896f1742068c23f80ed0a55242632786330c8a162445f8dd712be25bc2649469124a15445cf89811741148610c89090a42304a4e8c56d0f55148648489d102f6507c484852116362c445938b24962305ec1128633181e2c4460a8b1d124a25bc4b889731bae1b4c45a93a928aa31a260ac17b19ba32ac03f939d18f1303e1d58403082e110258ec86319512c6e10c8c1313a205ec1128b1b164e18cc63f8925076a303a290c9090c0214841d587fb11ca332c3fd83ab11ca2c72290c90904321484609cc17183a218ca144521921214844e8ccc71982218c664452182f6192c2fd8909044a507c30085891636304c6658ccf19063344374863b10521fc42088c15076a324c472824d275206fc2eb87c3117e230428b86d312be25744e8859710a2115429084bd0ae232da60acccf0c7605eca0f8c6f0ae232dc0768203117e1b4c9cd8c70982705ec2fd86010c662c743748c150a7e31bc1da88e5049a175c3e184bd08aa165c4a78dd718264ea49dd8c8a98df1ba42fd8403038e0ed4472824d0bae1f0c25e84c50d52013c03b92d11ebe190c0ad81f70a121eb260ac3b528d2303e4b78dd7181e4eec6088c139936218c64c4c1188062c7a607cc8910c6322a58fc41908812c7666b886319a92c6e5928b119656218ca1049098432507c30087f71622108c42d890916361d9460c4b1b8fee216c58d876519852c6e0bd87f710b61d041128b1b164e2c742b18551163d2c7658e9468964f333c651807f28312c760bd885b12de25c44b98dd70da622d4a2a8b1d037e07f40768c730ec631ba58fcca50ec6327a58ec1a31bae323464a938f0ec6323a58dc765164d24263fb842310ae20bc2fd890896230864a0f94611636305460e8b111822304c0be807f273a303a58dc7411636331c6608b231942))) (q (ReplayFast.packedGroup 6 0x24123f7c3f1086e0f2441388568def309c5dd947d16b64a7c9dd437798d208121afc74302c7109c42d415f838607ca056c58928fa28044fe8bd51726302418a81bf0816192c31d87cf10560fd41e489111226243447c89030a2e258c4e088b906be0ddc1bc82051092058c0af87ef0fe602b403186930ded1abe0e3840303e513be31c845709dd053635788fb074e05344d98c3310da30b24d9c3a7076623ec0a68363076a056c1ca8c151aca2f0c4d9863b2601305660a8baf1f0651ea60ac7cd10da51ec5e443639abe21b46ac414d876623ec24986af06c60ed43f083a7029a0cb40ad83952622305466d886d1b26270c5fb4cdb9a2a384c6c68b290f960fd466d4c1587660e54a37863b0f92166c436894f1bae30549dd8cea982b0e543e4863b0b36256447e886d076622e460a8bd0a8df51546918d9b0f9a0c54205842724715156a2a8cf113862ef2a2ac63302fe1f342cd894f11fe4d6c5eb929388164a4a988c4932622507e627886d18954c469888c2918ae507c5ca53118c761f242cd886d12b230dc61188fd1171336e2058cda9ebf18ec43a4951862a47ca42ec42708891f060bf895126c91b9e23f947e8d5f0ecc1b184290432070410888bd0bb6062c0bb805700a251bc37388fb1ebe1abc4368c708d5f0e9c1d9814d06c623ec10c81c10852084445e85db031605dc028805728de1b9ca41885d1ebe124c02c801d00360cb41da87e10f82056ca4783f12576216c413886d1a2a18ec3e4859b10d621dc68f89c711ea212437087110d5d3d7e7af8d2290bb0a74178883110b93d7e48e88711a511b9e1d9814d06c610a40e08219042222f42ed818b02ee015c028946f11f60ed43f09483074e0cb40ad83950dce4aec30d883126220a741f884931ebe525ca2a87cd0c6635946cd8315202a45ec15b91f2a92f331c3198cce9ebf3d7c6448cc719320c543e683cd8b360f341b04f5f9ebe515670992ff90e2247470c4f5f8f9a166c4ac88fd06ca52346bfd007055646fa373c3b3029a0d8c10c88bd031605dc02b83b50fc20e9c19686e703d644625faca25112d1b9e1d9814d06c610a40e08219042222f42ed818b02ee015c028946f00b2012c00e801b11f60ed43f083a7065a056c1ca931107e24aec41384930dce2fd431b863b19822ca47af4bf58f9621244e489c7128a23e42cd836110da2ca66c683151ab11b9e95d8629117a086421481c10422176ca3783a7065a1c4428a886d16522fd418a86e697eb35fc38e8c929653320c38e8d4491f70d8c1da87e10766520c0a6815b074e0e5459488fb1a6e2f1c6ae8ce50bce18ec3e783f52736256443b88fd138e0d94a2a842904324aec30d9311080e2fd464348fb965205341d9815b076a23ec6778d9128522f525fad2bb104e20c4424829d055a0ae48df48fb96520d8c1d9815b076a0e5447d8315292e10a445e85db10b6348443787651a4d23ee59483b50fc20e9c0a6832d0766056c1ca92ff292e23ec5fa8c4d1386384247dc3f5072a18ec3e788b9246623ec21b89452472166c20585e71725525e5dd8c271386348297fcb2906c60ed43f083b3074e053419684290382086445e82110bb6062c0bb801b003a012c028805900ae51bc97f8c7507ee3d7aa37c40705ba07d430d82f110b94bfe594815b076a0ecc1ca946f17524bfc662546f96520fd41d98363117a062c0bb805700b20144025801d00360ed43f083a7029a0cb47af52ff8bce1f3ca4b5245879a22e27afc6e7201647a415b91708dcf08640e08429042203f408488bd0bb607ac95d885b123a18a43b782f7135a09fc34d86e70a2a15142c29245107e490a594c363076a0ecc1d3814d065a056c1ca8da51ade302469683151c52270c63084290382086445e82110bb64aec30d9311080e336448e80fd1c5e2e0c182910286c705340ad83b507660e9c1ca83631ebe369471a8e1d1ade30246968315081a179c3f8817d16513e36376857d09813d7e196815b072a3d7c7c6946f25fe33927afcf5f177551bea37949d0f9e218c690549da8de056c1ca863b0bce166c4ac88fd10c6526669088b91b3151be0ad83951a5e387c60592ff8f9e4bfa3f5c7ed0fd635ca1b1c3b50fc20e9c0a6832d0766056c1b153458f961f2468a4363872a526c1b1885f10da52646b34363a9360e54a2693451aca2ffc7168e13105a1f341b1534590ce51bc9a2549ba93636a44338d9aa937217c4368d9ca933124c42f886d1a4a385460087cb292f22e41e6939aa92b46fc40591baa91f523ca4b949523660b047f0549785420adc15a8fe6a92b0aa41558ff8a91f523c8b18fc9055e453aa47d48f1f8e0aec8aa549385420ae415a91d6a9230aa41569208a91f0a941518fcea91b0a8415b8ff2a917053c0c95489a41a401c15791bea6ab00549aa548780ae52163559306a62307049885483802e009c0bb547b8c664c024d9cd590f9a3382249c5eb28f5067e2c48493129e2564369895b110e26cc0cf84991029520607182e4936305ec4a8933e8b5f01fc19144938b1216bc2ce89b1033e22c4443895b1376124a4d8c4950942256c4d88814a8ff01fc9d1547d82fe05f45c945238a462142a3dc5e50be62fc2a3cc6390b3551d6a3a8536a8ef18cc2cd547585f214d2a39c6ab0fc551c66928d1f10ca3482a10c80b0da1446688c9420a83f) (q (ReplayFast.packedGroup 6 0x219c6988d1b10e234a41d38ce70bda0ed43f083b3072a4d642138129080633c4a2a840b2276202c2ca9137226a1b84376847281f3070407c88b690eb0c842be89548cc720cc33147ef813e05122ecc6cd0b3325ac46944a5876a01941d98bbb176e21b45de401380261b321b1c45708fe18cc252419f8dda1eaa0ccc1cb042104162e485d9098502b60be88b5120606841bd807726d101961d980ad0926067c3e68065020a05840a683b5074e0e543f081990c6641ec43a822510da05f45a241998c66166c369897112b2221c1ca819928d2048485541058b32019405683b3074e041410c886d17922f5c47c8b94820b16641b18065033e02b43e683b3076a0e9c3f0887110ce21b46028c0d17922f5ca5084451172041491c89fd172a0cbc48081bf0f7a243c3f748b988162e54459d28b0bb624722ccc363076602b4032887110ce21b46028b1118190d8e0cf83b3015a01940a683b5074e0d8c2cc841d10ef219c4368c0c8b33219c4368bc917ae303447c842917290d8e21d87cd02c21f8483d4321813e3e320cfc0ad00ca0e9c0cf8321083a10a41b1941f11f221b46c9432190ce21b4710419f815a019443683a71abe067c056806528de0c842018d9311f2313c94585db25fd0c86222819f815a01941d3886d043251bc4368d5f189e23e46c992a510e21d9470c40ad80ca0ed41d380ad1aba38740cf843b0b32387410c8c4d02023644952876510ed067e1da80ad074e053470e8d5d00ca0c840cf8d91062a22cc2148598916736446ae928b1142176c590911b081a387c48e887790de385a0cfc1c11c3a2b5456b84030d5e3d3420d819f03de186c321818f07d608441f683311bba02ec33586770062037c662873f07f21c748974321876a02b41d3814d1c3a1f846ae8065189a04046c88403064210242224321864210742ccc8631c3d0c8683b912706b644ea080c3f511a902b603283b5076602b420181c70fc2040460487cf0b3210ec1128b0b10c6302c41992a5283a1d941908af7180516661d383b3076a053403280ad0202166460487cf0fc2071c20186af03de186c899886306ae0fe460590eb1752107416583ec8b3330243e787e1080643341fc8ba90c6630240e38403285620cca0e4101876a053405687e100ca18cc2f083a7072a05840808d6f02fa4d6c0ce88b3116a1b4c4b985990caa14fc43b8225170624942b385511ba238bc70486ed18dd21de22a8403076a1abc83a864306b237c4835845704ea09cc2608dd086cb03649a6410182c21f3c1b28161289102b603286330bc205341da83b3074e0e5447087cf0fc202b40b0939b12b221dc47e89c7020251ac69b4365843241ea080c39507ea20ac45c90cd06ca212420390ab0572321a056c7cf072a2f1c0568101085225464318c0a8203070410c8bd5178e0c544ff8a03041e084408285db031610345908c0b12a2040407e8ba9161624741828c0291c301940a683b507660e9c6048d6f02c20e540be88e1043207046d28315136610dc107818b140126ce10c8da5038205840f981ef0c8637c44d98b8301b633641f99074936718cc2f093aa91c305841ca8c6113863692032c14d076a0ecc1d38065072a358c5fe88e11c220584a248e2891c338442f3816115ca2b9c10c81c10fc238a43e7939b12b223f4a4c84031e9a106c0cf81ef219a063c10883f90162333406f8030916f10a445e92930422062c47081f08b3b505c2304485837e0fd441592ee820b4a2c91c818b1641040620381c1084a041408081ef2516037c9a5419f83163d32032c14d076a0ecc1d3806517e22f0c3e6819f172223e45e88bff090a10ec42f8c01254a1d944358bfa890b0ecc1da814d17fe1f8420181c70d5e44cc30d83f9283a2e920cfc9f913ee067ca518bd104321f8445b8bfe833f070410c840308363d340f787e10422063c0c5907b226602c4018835700a643aa032c14d076a0e9c032848513661f340b083950fc241ec21d819f0b3a3d7a4d9cad115a6312c0e384030432106c7a681ef0fc2384c108818f03161f2c05880312266037c1fc8cc0890b12146258219165236343f08e130f9622de1fa911f22662c8421b88a183164a2a242c7cd090916760bc817d185a0864945448582c20e543f0907b087a43340cf8f5f07ea05f4699419f8432315a032c3b309260e9c1ca817b00ca067c3e68161033a22c47af88ff1b3626cc6b2419f9ab223e46c64065874e0ecc0a68065292e107470992a510d61d947074129844a1112032c17b072a1f347af8d6502c205ec3e688750c12124c0ce88b11bae22cc369859d03fa221c4dd88b7114218e43188f5f0b12192c3f69413033e256c0328b79044a1aba032c6b500ca1a2c22580ed090a249c4c284610d9a010403e87950f2e04a2a52c2b7058a42a2a51cbc3062a2f42a50cbc9062a2f5aa4fc6cd01065276447898aa92f385442f8e12a8ff14c42c153ab8aba4eaaa37c8671c4123e64d988f927753d7e0b08f5ea82318a442c4c3182fa30c29d0c18f26954c4607e821093fb27f45eb52ef862a102c97789b2a603171c2e489caa527187430d842927423e0e2148856927f1d943d244a589d6504449f893b1016129266dc5f300ee4dca634c1090421305603b84be94032c8483849fd972a26ce0bf929292230584a1448fb8386136c31748f98a2e) (ReplayFast.packedGroup 6 0x17ac00983b3072a2ef44338d3110e234a443e852519f617d437688871a22125c233857706320c8425e84c102b62cec23e807710ea4e8a24bcd07092e150c32a45258a4a341c24b89a88a4b298c533817f0c8a22dc9b186090c0a181c2d78d1108fe2574460894727764cfc2928cf1140310243a192a48b5f15b42d748b794c6299c29f85490b5e344243eca6314ce05fc4b789731bae22d49dd8a0119e2056c20e89588def0e9c03c81f910da339a24bc6370c6a341a0dec1bd0e2e1c5463641bd9a0e1c6463b41bb8c821aba03cc1f9076a0ecc5dd83a703f630c46728013072a01e40dd81bd02b61bdc204843708764cfc6eb896f116e125c43e8d26892f1bdc21d807903f20ed41d98bbb072a0e9c0fd8c310376102499f8ce5037a056c21b8dd712de22dc24b8a599a5e218c69648b78bda195431a8d0501ba019237bc3b503f20ecc5dd81bb00f21bdc99f8dd712de34b431b886310de4d8c69784971a4d21f62b0855b19f2240468246f7872a0ed400981f907662eec1d38ce503f630c40dd81bd02b6296c52f84111a5e256445b8d2c837b17b44e1819d0f8233bc45a8409082225cc69792a50eca1dcc6938d0f0a9e34b431b8654837701e41da81bf19de01f62018419025101e60fc83b507662eec2f683a703f630c452c8a5d19ca004c2c983951672299437b8ad114c218240de81bb0caa0c8c4b9807d00f222d443e819d1156059a568c5f50bda23046eb88b512de06749b1815b0c6a0c646824a61a7764a249b281fd19de34bc20480ed14c11bde5dd85ed03f62d6c19181a10c1222c437b8dd708124d92532c53f0aba159c2b185511a0a349c67c8d0f0dda17d49d646f79672309c5dd8cf916b617c40d086f7116233bc6eb81a325124e3c6978a6194c2343a305c8c31292230432580ed08fe2574305852694c31dcc9524a018be606724ffc1c703e927f63dc89f78d461f7a4e3c15b12b11ef619787bf0f7a215a4d9c331194d23f645080f9251607041088175031e3e1a453c7df0d52169a0fcc1f91162375c69188a7074e33841da8d2111fa347c4d989bb90be34924d9c76510b64a942ed8ceb277622f461148fd876a21ac69041f9876a34840fc88fc92c31bb426241f98026293c52988a707662edc1d38ce102fa0e541da8d210be606740ad81f912b31d9442d88590b8e1ffc30d85a7132e1aa44d648a787662edc1d38ce102fa0ed469087ed0be6004c2c9839508121094213841918463494675882d277606fc46088c70f8222d448189d303420dec1bc8851006e018435c814b04b2235c453816683f307e469249558b0a24042c144d789ae00c2480c5f5063123f668f88e190d6348a45cc429088920f602880550b4d2056320817526ad131e0e081f4894b0fb49d283e689331a6c13f4493a55a4d3a0fcc85f1a4507be45082130422063c263414da5a6216a07bc0f701f600c207cc641251622840e085c9031e08440f885a70162015401840c5838a070c04b808d006102b6029946c80cb07bc30e81f88027004c0328395094a34541d38ce102fa0ed46908d230f9203e4611885f1a4a1fb41d984930fc2053421e843b044a2cd40628ceb2776102c460921124be258445a884307ee20540d0927f18e21b1408d80ad205e0924a3640c5a54a21ac062414d80ca004c68a83b51a42348c3e487e1074e338407c8c23072a12940be863b029a44cc325885f1a4a1fb42c483b3092621ac68f8445083a210c41e8ceb22864eec0df83f7117e2304638895f12c222d44ae8733102a068424c8d010d8a33d426588871a15053621b84032276102c67540f980ca004c1da8d211a46217c69288bd0bb610a4435885b018b1d9468f401380ca0ed40098d2d018a218c69740c580ca0ed400980c51672089445c806500260ed40628b3914b6297c68c83a719ca12942f6814d01f2309ca34896f1bae4eec67788d5883a100c09448b980ca004c1da80c5167234b424b88b790de349a24bc53f076a296c52f849719f215242aa8d0f1a0a16be3b184cf0f5614d436b86e10bae513a24bc53f076a296c52f809f06421bb444387ad0f56343c37e86a50eba150c96989ad1a0a215c284843b028d0316327801300ca0ed406285670ac615742a88d2719f234145cd8d0e818b0ed403280131a5a21bc062445d935a057642b92d710b1031625283b500ca004c68c83a719ca05f41ca85ed28d225cc45a819d02ba0ecc4b8893d021a18cc1918b5b00fa01e43f08d270dda221c68787651a4e296452e87ab0f4a15dc3888d05099613a4276859508ba031408d922110e6486c35993d48027129403283a7072a21b468d8ce70c6605f424b8b3b002633ec240c5630b5d004e4368065072a12944338d311a3621c469483a719ce05f424b8b3b0fda18cc2c48a6114ca17b432284910dda21d4191946900f201f44b7897112e6256c49e8961116a06740ae88871a22120445b85771a0e132c3b287a50e2213a4276859508ba03140098814916f1d943d548878ae21d8c3d548758a7e15443d587631a21125e032886d14c6299c4338d31029a089424b80f91851125e1ca8065094a21b44388d29074e339c3f6817d044a125c44393bb038e33c224bcd1b0c6616242f686451182375c45a895d12de06849b18077092e14fc67d81470dda037443a4887844a053403284a510da))))) (q (q (q (ReplayFast.packedGroup 6 0x28dc39c8a5c9e53193c227802f15f21fdc3a083331e5253862fb94db8c82169a794ca1b14ce2b643f285e10c66536c2ff85fb140e2aa40b0817b0ac2312c9ad9071067a3ca2a6dd4db29c1538e2fb85a6a9c316340178451004a177440f83b703255356434886f29a9537e2ff858d08a21fec0c485dca9ab1a0c00e802f15f22c04a6a87e502ee53761db85ff264d5356341802f0e820ccc0b894d529b30eac2118446a9ab281c3a08a9714ce29fc18a8397076a445aa65c3b708413cbe34194cb16022be43278223044a08642c6802f08a21fdc3a085dd066617dc2fd801d004a028c0178177143627a45338ad9140e2aa40bd85670c66058403f8c4b1e5e0cf419154cb84460864341802f004a17242ed819329962be41d58b010d06113c42b94d50c365362a6dc3ab103d535657c87e507564c9aa65c219005e0094111819308462c025d4cba903fd41060769040a9931a0ca6594c91516536c5398a5315d20404a6a54db8d06532c01794c90666531c573844f0ff60eac574886115d6108c42b838d0c36172440f87e529b3169c0ef8440a9931a0ca6394c915cd535e0e3862ea9ab086450954d38bf650baa68d071068e41aaa67c73907ee1c5c8eb54c98e825322a65c683298e2b9c1da94caa99b106422254cb888e109ca64caeb10c22ba2a63c87110d62ba24d2c57113490f1e2d18478878b0f1c30883c4a7971b6c9e554c58fee515aa5ac22308913a96a5a8ea51d860ad47484ea585463a92a5acedd1d2a0aa475d4b2388320e0a300c60116453b86a5a94c5056a0b0c77054c59d2a0af4756528380aa1a9494154c38ec21d6c3414f119cd23c442ca8efaa983388c71794bf90c638c2a5ec2f5050152ee11b823507dd3806326864f16d238042b18dba8e1f1c3c3414e839cf63a0c15a8e72a2d3018c8b452bf84564afaa5cc5d10baa098403a54b7846a0a7433c80309d4b0a8475254b59e163b7415c8ea4a96739cc73d82a11ced52c67398e8b057239eaa57ced5057e3bca72dd4af1caa396c15a8e4ca95f52bc74a82bb1d4952be15b82c11db952b60df933ea95725a44c25211854a484264ec4e7193952a628f8b62a94f218c5ec54a385ce1102a4cd49b1b49525e580886715d151be036806905fd51b60768e5ca8d71be414754698dea1c8aa2acea510863ab2789cf131e2220fc7854f1390862104789544d91e64f52a24c061277d50ae030825aa69b193432880b12699507e37d828ea83b1934281857ea69b04ac9a645d98d1a1e1435985d90481505e3c294138d661b329eac063277d1ece3d98932a77f1ae412c53ad8e5a1a0a9d5c0630d6e09629d2c8671c494d6e2f09468a6af09649a8c6cd269f25ac46f534d80d2042a8fbd1f7060d4d2e01f8878a5ff17fc41152ef869a0d448c852e38082118496bd2e3019549fe01c8f46a4bf4b7c39152498d664922908c0a92421492634685d9247300fc7a35221a5fa11dc0278282a43712cc97e52118df60c2c8fbccc9051d465e03186b722d30c2c98f8258a2a3195c32e8722a26f24c4448513581520a3a856d135215a0d5c8b7513586820cfc8415087884a421a899c22300c9449e06d8064a23711fc2a48526a10f087c988420ba10e42ec8bf83452449081e1058207088d42c61a8833b22bd421e84390b106a245d2843c3390676421a83ad07506a20cec8bc5075a3020d14914475f8ebe122c29a502f8c7e133c2b6872f08de143225bc4b70d3e013c23c44ef8bc613ba7f6c69b0d46206a0a8c151017200c27c6c5b10b7619540e481fe9f0f190c07181f69c2305c432085f90b4e265c354935103e24d640698477013a4d7c0d74d5d9ff2458c16292089a6f013c34f84b708ed34be009844099f305c42d343638aaa0d8a662d16d0582401a660ccc12316409415b92069983330480082b51fad330616082bb22d132de8088fd31f4d328665091890556408a650c2af05523f52637d1d31fda0b048ac4c6d98da31bc8c982bd230931be15a82b924b931b68b2920f05864802625c5e1277d30c6409901697e3228c4bc4ba98bc232825cdc07908812ca67d782a91f592c468c49023056e4812585ccef0816309a582c7090e492bde088811f27a607f2572c2a1054e0a948b79229015a402256ad1e723ee0f0c8d84ad1a2ba465c153916c94cb3f6c8cb82bf22d9298604c808f0061297652e8a6123e20a848bc4a61854e0ab48af4a5da38e46bc15c9150935326a452e917b06aa420252ec35306a242d24d4d22b215a0d748b7493f927e49244069226927f204c405922a90fb21f47e582a11fe921f615582a522bd1bde7f191af056e4542263c4c70aba159c5f244c79612156c58241f98432131a03cc07903f20ed437b8c2710da30a237bc1f9076a21f437b8a5f126b21b4533487d83f20ed452d886d14c51bde10c801311fa1bdc1da81f908522962294c52910eb181c32a46f783f221b437b842928991bde0fc886d10e234a40fc886d289a004c43a887d0d461a9437b487d90fa22de42c885b0ffe26b243ac87510fa1e9442c86d7135921f63ab875d25a626b47c148758dc224fa37bc641117a17244ba46b58dda32da226c44d0d6a24d44c586cc8c0b15fc3d685310f491496119823104fd125e02b85ac8633015c02d85a680f307e403c886d06310c863208974863301e437b87ed03f2) (q (ReplayFast.packedGroup 6 0x3cce0bd87c126ca0d0479949bf9232118a491c4cb0346248c2da89beab5b19bc33f87deab5718b40fb54098cce5022ad4d25306ae460a856d0ad22fa488c1a290b684cb3d2413285a6ab4f19b433e87deab4b54943e68e18a9d719f433c845329d547768ee88ccab47109c58155a182e233e411183b3035a0284027950eab3f004c224559d896612c4141959b80b64f1aaccc47527de0164032559788ea11cc97e804f0d3e0a0aacac79f10a9564e1ce839b19cd564604f8280ab1f015caa2558d8cd219ac41c558b80aa07daac4c15306654ff632085ad25ce552c9fe55878c8216b497380652a964e9aac2d3b301260a0aac1c7b50fbe199c401558183ae18baabfc719060a21ee06390028913122443d557da5ba18baabdc703053955e6118823505b955de203873caaeb55d4207840b1acd55d66ce84111a6555ce8fa834123cd55c62e385c9071d3e162588f84aadf1c0c39b556d8b8e17241c642658b92171c1c7950504c955ae3db8838aad3122404984c2aacf19a433b87deaacb55244fb52c988464b22ab1d55f2245558616c873caabf41e40cb8f42831b0e241c8818d06655576354805525a1556e0bd9426aab320ac4148da2aaaf41d485f90892aab0ce485955539002216aaa8c5c30c5d553e32792dd016a18bc418829caa9b1ee4a94554b8d461a942d655498cd619dc39b540f8c96503aaa3cbd711f22ef2aa2c6a7260d550e0098280aa8302d4072553f8c82547e973951e89ab1d8c26a553d891a14f2a9dc6410c5d4dee32088a7914e4aca132c2650061221e05d83028dbf1ab4a2044d59302221c31484d50dbe4deaa9cc41d25493cbe2058f2eaa6f0894a9b53b3a7660a0aa9bc407224d54d66df807f16e154ce073951aaa631cac34153b3a766028aa97c25f1c1a1d9c181552d8e3a031c27655018ae254020a7c1c125160844058814eaa5729d453b8030a76f130c9db84c0aa531aac3ef55278a7214f42438586aa4b1f243e58d16aa470fdc92e55218d560b2ca20543584be50d2a8fd2fd0b592e761a68b9caa3b15545aa54fd8bf253f2a8dc17b02b6065c0915519844a10faa8bd51707360e74671551797720e645e25389899603b40fe93890a4d4cd631c9334aa2b05b40ba8030aa271c6438e8da0926f1b5c37089ac83e707cc49b81f4a83345aca4891bca46f10c44199231838e1014a0c51dd838a03540fa43c1a462477491b83c124b948c691891d7077a471a918c3c3077e48c2a88c29d0cd24c1a47dc0270b2223eaa87ccf90bf23d24a7e535f8b924d7a568cad12a1e0ae415091e4aa1f487c15691beaa1b401c2ca8f9caa17060c0ac53eb8b8e4faaa84c61b0c5a07c2a83cfa91f320ae47ce5505846e08cc1c755038b9a163c199838e92af480c9068595214512fe2e289568113131425f869f25a1021e0438001011154063b393f8a81f06fca074a0f82064a82506ca0d141e00c250cca19143600c2048c187012206baa7fc299052a0392a7ec171256506662178198a88f20043fe83308fdf15f43f7418f8c72511a0a7c18f029e00c29cec0fb011a04fa708c2211c213d7e3e78f5e8bcf179c9ce40f5842e03d205ec6190179539e1da94e6a26b0a9489a4c4b8c66312a977c35525dd52461509490a6e717cc9b943c78d520f1a9bac64326e94e6e2f3939a9303193c4c042438452090a96dc23725b553ee0b085ed0c66166c4a78dd7267d4f062f08633278153e60c294f889af14ec29c848d09ad53e610e8f4ca9eb1ffc3fe89ad11ea216243dc58b10f553ce2c586410a6718bc05ec0bd0a6553b6227867d0cda1904a7654d58996446a988c21703824c42843c1c1210d485606d82e2a3c3478490a82a324d94d762f685e715a54a4e321935c86c7113c67c867d0cda1f9411293d106c64a362018448a427089420384488bcb179452587c914cd17963e687cb15b10d8e11186790cfa0d8c1db85ff29ba20e4229858d0892207c0ec81eb0ba618ba277c6790cda53a4a7b873886c74a3433c802b29e60a7c14e867d005e0ccc336801d053e4c1c2278cf90cf219f434086751e5253d41b18ae915c61f3ca7b873f29aa2b421b1c44f19f253d42f2829f0cf219b41b18af915da1f3c04e94f7154a1cfc55c8ad10e3a155427782b7243d0d8e14f844f0cf219b43e6886d10ce2bbc580809d25262aa456694f70e7e2af4568845706c60adc90954f7889e114c32180dd0af6143aa7acad915ae21b456945e58bc21794573528d94ce19e433e86750cda294c436928d29ba218c53554f3844653d420394f2a9eb28ac51b886d10c628cca6e8a3aa9e70ecc22454f18bee0c82a74c64329d150c620181c7083a50c267cc64119f1289e5138a3b0e8a28baa77c3b70fee4bfaa76c7df12e953ae41c862ea9d3113c22980dd0a2932864d490c10672422a04ec57d013931be6508c6ea9cf1bac14054e587be18baa6ac3b314ba0ce49f2d28f239a0ae48d8528f85420ab48fe4aaf8bfa113c22886ed251d2a7e20793e4953b2a742a18555153d2a765578549153933e62fc8cf8813b113c228809d0bfa12fa949c575252553267fb901b054e3f92949c45308a2519a648c44f08a23242797c1bf17513ca6a64886910de1a0ca638777003a00bc79794d516023ca494992bb1f1607043578a671ece29fc0f881f3152e0c543928407260e) (ReplayFast.packedGroup 6 0x2d1228dc36104460894433886d0a363034710817b266a34c228dc63509ba21b42f5851b16962f5c54b8a951b26157432a896f12e225cc0098dd703461b4c49d88b5104e362426a95b51af2165c03f880b1f01209e0bd84dd128203b49c893b91af2080c23e87430dda102442d87ab0b8e2004ace84c319b634e228dc635037e209c28d855d0caa25bc6eb93bb15772aec0bd95e717da20042119462957707f40ff80e7081256cc6aa8763160621642eb86290a79146e0df89e713d22c345b88b6702f613545ab85552c3a146a413c1bf0c6a132c2a1865512de375c0d193bb0a3603b4ad285bb03f9146ead98b4486c3088c112886710da17ac28d8b87181a526c6fa817b037e0d8441389611c1a133c2b687eb1baa01fc55d88c116c307f407395ba957722d40d0839d1a611fae32187ea92c305ec433886d0bd603b40fe88c31bae16bc4a4896f0e864d8c303911b11ef37542bb819e904f190c29f85510ac638346ea84cf0fd7119c48081dd0a1d0d860df8867044621b4606817b044a2e1c71087eb104e4d6c5d489710812097c47b89b9074e0e241f883131a620e743e6816106c1209e433886d0aa2158c7068dd51013133ca8047eb90ce21b471081bf02f635cc3f5839b2776102c4608ba9116a240c2b1937306f6550c6ea451bab66146a294c1fd277218240d1896f26c5146e28d886d0a52360c6a588f91a0d14a643681630a5258946aa452990da0894111880502c62584af385eb104e03b429485c70bae1fa43fe8abb1012350469c860b28592026076880917ae35e403f847f26fa4dca55dc5772b8d202647c8bbd100a0e6c4e1815b26f514a643682250446579c402816312c2209c07685eb157614a46a08bc91a7201fc0df81fd253e20243054529900a03b455d822310da17ac2948bd7073635e403f933a9577190423389010aee16940ee850f2b9213249c5452981da17ac9dd835f9186375c4a4896f06be14a24b0c9611575058ea3385d702c52aee2f58b671b122fb42b181bf1b7224046aa840b0736056c3e049618aa2209eb118b448a3756cc28d465383fa16be4618dd7129225bc294451b8446089443695e70a362d846c18d4b157a2aec6ef81bf08162ea42a885631bb213546d9451b90da088caf382250a362d1453e8a7f1a72357c0df865326b625bc6eb85af2bbe07f2329c5510ac635544c08d408a3721b411195e7044a551c4138b890bae519c28d95352c3d146e3f6886d0bd6194c28d896117d92e26111822510da57c40b1961f171210e45814b898a325884b138b4b1b2603b49ad896f1bae004c5c48202ac4f0e6c3f685eb037e4eec2058ba911822dc445a89030c164dcc1bd95431b7d57c641387ed10da17ac329851b02c657c45f641638ec6058aaf8c39b0fda2d9c6c485632776102c6dc88c1116a240c9b9837b2a8701dc12886ed2a85146e325855116962dc40df93bb0b1222fc460895d0a36257aaa3c86d0446579c11296232be2175ca3396250aa254d6a9a9546ac4b344447c8d88ac472cec47c8b4aac432f5c205961aa8cf133c2b69466ac3f36247978df8ac3b102c5d455358736175c2e385eb2c3e2dc46c980ed037e4a7c03b961d2a69587e1cd85d70b8e1fb42f5864b0b1218cc9ad832312de01dc6eb895b277611fc6bc961d8dda15dc26249618a7e175c2e38b671b12158c9dd8db9118222d49b9807712c1586e5eb8b0d17ee2fb40df8551175126062678980ac3315d4a33547b82c251ea99ac39d2669585e07b813eac2b18ac0f853c38b8e4f0a9c3c1cf270e00c2affc0c32bfd584ea7a8856ac231a94968560f855a43e2b06c15b13850f1e01c86930489016602c83c6ac170b148885609850209ec3709306ac0f1ab423c560592da237ab01c5a71e92265ab00c1cf07d557fe09f814701ce14fc29345d9856a1762afec0e7255157ee11b823507cd25de07f876712ed57e623f8541094d57de35286a312e957d628785132be71a9439c55f18eca2152338c6710e714a4e0e39292abdf1c0c1f4529388064a4aaf6c71129920acc15f91b0a53f05ec94f81fca68f4d1c1e555eb80d200c2af4c57b028d579e0bd817f1791579614a82dcabc700e412255b59af256d46c153dba7b6143aaf0c4fd27dd577e0768d54818b15ec06255dd88de16b2aedc57b0285576638e87151909575e0df8a9e818b03749ac80c5028d4f8e2a093e2abab097c40084330721573e2338cf8880b1014ae753f79c2217e40b88cf9038a070c2388031012a4fdaae9c5cb0c5d57460308cb1277d573e07181f4ab9b1f84ae4c6290c36500423795c8ab9718a430d85a508ce5004ae4c6a30a19571e2d284670fbe1a7425e55c583464ee2ae1c57d0f5957063e68d10aa17542c0184dfd8eca1dcc6fe558b99f2543c32081712b1510ae2158e409c27384c9a28d2285970b2caa055bf853e02ca239c6a508e5449e20291269c274d143e68e12ab7b0d3c19e83c8912f32c444b55bb8ece14e2adbd2fd2b6e11da386c70d09b556e695a862eab4b151c29349418ab2132c4a05525ab4a5494694432988a20ca2adbc6a505bd4cde99b81f6ab6b115c6c955b3900210cc58153898abe031c38c84ec8b6b192c26580ed0a8e4e240fe85b512be22fa99dc47f267556c637687a6851b4afc030828cab57186cad555af8c5607da9b2d51527f9))) (q (ReplayFast.packedGroup 6 0x584a148c9f1ae105d643783610c0e05d458d84f78e82300a0bac60710c618dc4379621038e190c1b08c071816282c504945b044a100c587855109ee05d40b689eb0f4e2f845e5817f133127ae2fb85770dd2119cb1e49998aa203b42f4892508fe25bc29381a3133113de2018a091416162c0e3864303ee3e1cace94e3175a1f6c27e850909ee0fe477f8e012b71181e2c5886f038e190c0bd85ed0c0e193c419862f099e08941b08741163654e45be8e030e86146a303c6070806327a303c2250bda05ec431863710de58841b0860702b627acae38d6d072e067445a89732ba64d8c2b585511c0d27ae1b0962102f6181c0b681dd02b6100c2f688630c6e071c3218e6d0bee280431490ad033a22d44b993630a7e143c3f5844f0b4611bc98b92b513d624945554a0182b617b40bd94bb215a067445a897326c6280420c83ea94033f4c497867d0b4a28049ff8b590a922da29ffc9250aa236ea856c395163d39b60bd9645083215dcae585a5125e0faa303c4030b16164c431863710de071c32181f71f0e240407095dd2c8a5674a7187db089e13f428484f70c0e18bc73695c71ada4ffc6e74e6dac8e380495a82372bf610ec8564e018daa1eb2303d4550c0e39b41ab8efe8c0f181c7005647872a1bac9d9564590c618dcada8dd31ae24ffe2b1807f072e0c8a218c43127fd590e3758822ac831aac3f2563f857e3f3ab1ec4bd26ea0ca2b1dc175290e4c1c23794f0ac732c342b18bdeac6f00bc00e8176ac6b4f2c14156338d4226aa66dc5a319b558c61e78390ac5f1a8c3f255dda90a5774983562d88a6113c28a4b659c06159c5b2562b8dd60a0a303c5510a92181c5b956298b22163c1985627809a5212b12cb7d10de2e0a695d6231a6221bc695562390d2218c6945621880601e458f561f90d2218c602561d9816218c6044f818aa2375c0d185bb109e3e02af8d5f110de21a460655f1980a218c60355dfabbe21bc434856726b63882aefd5d31c3231ec6e655d38c6e218c4928dceab93572443788691c19572670388631c09571eae3886f10d22e1aae3cb7f10c62e02a5fd5c710de52faae3ce2f10d238d2a9ec4cf2a79570670588631c1156d65c288631705569631b86331c3956762fb85a899b74dac28a49678e86279a43fc17b12f2228c4b988b512de375c66d81a08f4f0eac58f45bb8346375c0768203040216ec4b347498ece1d24314856d0fce1d7c22892b50e5e143434f87a68e931934267856d2ba61f9a077c0ef0e9221faaa3c05305950e762f5839c872717241c944ed8e3a13b2aa1c64301c61cd4289851508d2161258ec58d163954d60d28280aa5f57046fc54f59b1203b45a55463940a28045f6545b941228045f75435a55a18ba288c5150a22133c2c2542da4f6476c153920ca7f319b433e87e2a78b1aa428a53bda66a07da9c7c47d28cd14e62678538a71718cc2cb53838ace15446a84b2581ce133c5924a018b161934267856d0ebe2802981c64d26054cee23885a6a5471934267856d0ebe4a8c397872912814cde0df93bb03fa039c0768d57164f133c593456b899e15ac3f553358c8618ac0e985149f1324a44c34f818aa24ee26ecc0ed1a81357e21194349a834ee42dd852a99b7546c0cd4b5780fe00124f3c4cf0ad64fe24dcc1bf27762f14aad8d5090eb107c4dc439d873a4c8a293c8c31bae25244b788750a4d2586326875f12811ad61ca93228c0f24045ac4361844a219c438886d0bd60d845bf8e33044630140bd86071b4254e43a1851b0ee63812303c36110e221b41118c0510ce38cc1128b7f0bd606fc3038e0512c2375c4b786b51bda23de31a93c48d6b21b4438836110ce38cc1118c05044a2dfc0df86071c0a258446088b502f617ac47b8dcd00fe1ad24b0d3bb295a35ac204880128b51ad635a81a091ef133c2b5877327f1181e0bd887110da17ac2a880ed03fa23044618dd7116a25244b7935b0caa38643038635223637b46e6890102b64c8c35ac39d1a510d86112886710da17ac1b081c713ce2e1c1118403181a23dc7068b571bea18d42ae865512e622d44b0807700fe37542b886ed0d6a13043d685f52c22004c02d828296af1934436886708062c0457f81c70c86133c2b6875f090e37542b1807f12c222d44b9935b1c42162c500d02f2b7125869b98c9f1ae5121e2b684cf0ebe1934243938312821cbc23492a292831a0c95a8f8891ef05ec43688670bd6154407688f71bea18d4265865512de25c44b98dd7034624f445a820312824ee42048dd50e861104376839500261e9499186410e22056c99b48f78aa205ec43688670bd62584304865512de375c0d193b9271e1d0c47b49e796360d8228dc55101da146c2d7896f03fa209e30486548a3703b46eb81a3040628049dc4361844a219c43685eb04460d8431a851b0c82209c5c38c0d293615740bd81bf0caa25bc6eb81a3277652b40fe89e71ae61024073952e904f18d42f5882716962f5c54b8a950aba05ec32a896f12e6375c0d188b516ae36243b184d51af201fc9b98d39171320045b3c42310b52d5e54a8a97128203b49dc8d7904061d0c2fa86ed0812216c3d28abbabee53d2413c635037e209c2ae865512de375c0d193bb1576279e26580ed2779209e31a89e713d2209c2aa854316ae13545b348278caa25bc6eb95b32776) (q (ReplayFast.packedGroup 6 0x243c6df8cfb164b17b4207882d037e0584a7d95bd26452a9e9d488c1116a218c0ba86430b1612f45ce84cf0ada1d7c8178b250eb21ad441c9303038a07440e994e30a26113c23887332a8a1a0c14e8aa7146a158c63746b58bee17b43ec87f52b3a207c0ad86b48eb315b439487590f512e769d488c1116a22fc48785ed02f6218c207882d037e2f6403f88370342066c5ce8d1097b312f42f688630c8636e407685510b5e1d0c60a8bd903be304ca714c15a9e2304e3758ba297b3218c25e858b02ea190c37587ab0f4a2e8c28187290e6613c4a71956b2c7632a40e88e5b0c5d2e8e3d584fb0f4921fe2f48836894f218c246840f105a06fc1b0864b297e587457a817b0bda4ea445f88c11bae22d44b784a71ba215dc2d48e1d2b4a16249ad895f0aa213243f3d5012b8116a62338ca3120217d49ba815b02da0ca460a819a894f231c4e98dd712de230445a893b0bda05ec1b094bf10c6190c2b1807f124a06840cd95a502b6162c41b95c10ada40bc253887f03aa500498144a78b5216b42e284550fce129c3a185b98b72214243fd02f0ada34b43ef834d06761ee491648378ac603b441b448d82ea0d842468da710fe35ec6d485fb15322a6c5ec886f1b4615dc37484bd1b2a2e8c9ad85511b1e362a5d1c9710da64e6c679487f82ea12345ec887f1b4621bc6d4487f80fe158c2f6817b02ea0d846d38da90c6e24944cc89711b161b4c43f8c131b2921fe3218b2510fe2c9e0738b26891b05d44318bd710c621a40ba8da102ea21a4431848d02f636445d188f10aee324437485fb10c6364c54a8d39082235d44b7935b0aa236246c7c4cf0ebe279c4d2875908d21a0c1da87f511c935d64318dd71f02080cafe8d88974712f46d0448d8bda05ec43481751b2212347008d751746363c03f935b12e622d40cd816119d93806431817b1af2364c31989991b1215b43b386eb0f551236431886902ea36846c885f70bda05ec43181751af233c403f848d124a182470088c1116a06849bb83951a72380e3fd96429c0304340fe80e7164e53d2246c17510c604346c88d7900fe158c2fb85ed02f6190c4b7897312f2375c7c088b5114636240d0819b099e15b42468b252a653646431817506c2369264fc5670ac6373a609ccf3273636a25f7c6ef09852fae3dc87e4975b159c2a88d849747159c2b18d7496d306fc0bd85ed03fa03b46dd8dfb00fe066c0b08d12937b17144de44bd8bee15dc3748467097a175c1da8822964b15b4267858b0c86077c0ea81e12b3a4c0c28987292ad52aae1d58ba09347268c70593a917d528265ea896702f617b40cd49eb8f9e36424d1c0ed037e2a7c0fe817b1815259e6bb807f17a922c6303896e82eb088c0ba483788fe149a3f5c7330a291f063fd93de8ee312dc02784790d522082303c5510b75146e3a18b24849f038c3998295049d11be010892e82eb0d840ba846f0a361d04604451b8bda05ec237817506c208943a0953917061d0c28d87731c1111be0ba846f0c0e1d26b0f8c0c8c0f11bc0ba81c70c860d846068c09044a100c30387a717ee579c4f58633161a2f7c4cc874917d9181e0ba8225161a100c1b08c09140e071c32187eb28c658e45ef847f01da17a42938c9f2bce2f242088202890f0584625446f844a121c0ba962106c252fc23787fb0756534c20184172bf6571c2f6817b038e190c5b4807f0c0e1dc4aef87c11c411dc6580807f0ac60eac3fd85ed02f6162c2fb8c8110461f64362939f2b921934267862f106e4f2a303d5c716d201fc20184172bf617b40bd81c70c8621a430395c90c9a133c3b895df1c321f064b9816117451dc657783ab0ff6162c2fb862f104620dc41a93ca88df121c11295c70bda05ec0ba962108de13dc6b98e33072e159c55585ed02f624042b5815b2b92067407688b1116a375c4b98a0903f913de2f6817b10d235ac1cb87f1082213dc70c8161033a1f04458861111c63e0442889672b9113de2f6817b120215ac0ad95c9033a3e04458446f86c2121ca5f82252b8e100c2f6817b02ea58840e3864316d2158c03f8bad15fe2c046b98e33072e4ddc27b84811162572430486331bae1934267929f1c424cfc073858b0bee10243178837106a12344d181dd094a0a6414a951519b654f4a78877108de3ca24d1c64303ee13f42d3448d8a6e001424689a2975b01fc2f6817b10d235ac1cb9377288a12025b4cdcd10d23752555ce2102c2304a3f5c7eb03be2402504c60926c527ae2fd857719221ba420c95fb0f561eb43b0875b0e5e1a0c95a87f507d61ee440d47eb838e15dc4808ca30fd605b431494bb13d5121e1b08643038e05d41128403113e121a3a4c4192bf61d2244fc4031401181e23f85490bda05ec03f80ed1f0213dc9d18527113e546a27bc5ed02f601fc24080ed0c124a7a243c5ed02f656d471a8af5163e1d241ca95c10aa23e04458896f264606849ad815b00fe38744808dd082eb0d84437848702ea181c27b4175890e0a2c0ba886f2c420d8430387411c2e24446b446079636121e0ba88630c6e21bc0e3864306c2181c6038c0b17f2089420185e1161e121c64f8bca890f2824505817f15562f842bb86e9090e2fbc2a8865512de375c0d193b916b31d0c3d54aab82fe28244cc874917dd181e0ba88632c420d84201860714030ed458f46079c3e) (ReplayFast.packedGroup 6 0x2b2c566854b0b490d7e3fb835e89ab058c6eb896f118222d424681a102461fdc2f6817b06be15ac32a86371b7201fc6889377084e04342c284d486bf03b42a8835e82c712340d081230fee05ec0ba852702c606fc9dd94ad03fa1024076885b10ae20bc2d485fb0fee2b2c5668d55122e0eac37188228b53048c0d087f7091a05d429385fb02c652b42048857105e16a41d58c8110461b8c22081df12021f922d4c86f1371058e3fb81628a4f12340d081230fee04340bd81750b0a058c0df93bb295a07f420480ed09ab215c31488310a4e13522b5c5670ac636d226ac4d510ea355226ac63709aa12041ca84408a4f190c20381e12be9146eaf9850e89ab21bc6da4163975a058c6c4886f1b0912ae03f8b9e891b06840cd812283731fdc2fd88e50aee12f4374843b10361eb442b86a328a1066e3fb95a282c705ec07681fd04061824204936310b625bc3a195c4824717b40bd81a106c2048c0df819b037215ac95481632b4a039c0fe88bf1bae1b4c4b786550ace38bc70b939b1a4d06e60cd8123034204341b081b9091a12ac2a88b648957375c4b788c1116a17b49b186372b4a382448080ed0b5e056c3a193231a5a109c1cb885b100235ba246c3610342048c0dc8dd712de230445a88bf0da6066c2f6817b0aee123432a85511c122b1c2d48df72736343a246c5ed0c6e569457a85a8837306fc0bd810d03f612aa0cdc1230bda05ec0d0836109aa058c0dc848d1182375c45a896f26c618dcad28dd100fe066c0ad84270ee6216442d882f0b8e4dea246c4cf037e05eca5681fd0812039c24644d5837e05ec08681fb09aa12ae0fe84ab01da36ac4378e0889ab375c4b784d51b6e382431b892489ab375c4b785ed0aa220dc9b186371ba112ae0df93bb03fa03b4ad98d528373159c2b18dca824717b40d0817506c2369431b81230956361c0dc855127a512ae5498a9109aa129e4378d9e83732a4c54885ed02f6193c08686431b0e03b42a881fd040619540dc840912de25e40d188a327224ee423e874310b2216c3128629105e20c42e385db10021ffc95b846928661b742bb84c31b3e550c03b8c97060a049a091c17b034205d432183611aee259c2b18925133225bc4b989791b0e375c45a88a3099e28240ad81631b3e129c0918127080e0c1464b44a781ce109c246c77308cf4ec442d41a1894e146c0d08c0710de30320d0c5ed02f6146c253848d037e068423384ab03fa22fc6eb86d312de1d642b38e331c364e6c69544ab81ce03b495495c888cf0d84a5f85fb0bda05ec480856b08ce056cae480ed0aa207f44608527116a11f40cd807717dd06861b0851b297e17b40bd84a7091a05d432185bd00fe0684aef8973116a066c2558e2102c234aa255c17b10de386c2f38d2a834316f403f8c9f0bda05ec2fb8d2b0c9623046eb893b116a25bc0cd81a126ee4d8c0ad83950c6e538c6b984550ff64d0c255464b8bee16f40bd93bb295a10243af8d730756192a3afc5f70c6e21bc2408d6d072a192e3fd8c810fb2063612f818c8b7b37544378dce8a37146c25385bd17f218cc1b08c0b091a3034325892517c223c435acbcb02022efa325c82b0c6617842c483611816190c4b789711bae503c36988c5277613245e5841f075611041f881e1177e1f3c9c5940d109116f62f6817b0a36129c24685bd0c9623c499b8dd712de1d642a8880911e2355c70681011a25192e28d84a7091a06fc1b0864b1c6a387cad2882b0b121ad445f8dd712be25bc26487590aa21f9a35ac809134516f62f685bd099e15b435a88bf1bae1b4c4b787590ac637546e0939b19f91d669ad86550c6e388235ac17b037e2d822dec5ed0b7a375c553896f0c6e4ffc9b145bd82f606fc5b481fd116a03b44b98dbb18f637ea28dc4a7091a0d8428d8c0b0bee30345df81010b7a2f2a28dc4a7091a0d842f6851b02f615dc25e856b15f6268c94e85a88a3705ec2c581750c860d8428d85f7153e133c2b6875f205e1d6459288bf1182231445a86b510724c0c0e881d32b3a538c28987c3089e1c443418a6915fe0fd431b882b10912c960df8b2703f92a7e2f68a9f1bae25bc553863727fe1952553cdd5106e383254fc17b037e4eec0fe80ed1aae16f61d58e028a3705ec0df8e351ba618dc4cc89252b8225bc267856d1bae2d8227bc40f037e03b42a88a9f1f1a149a253c4a710c61234207882d021a05d427b961f164a2fdc28d88f11792579c9dd87f12c36231c4f389d30e86214228dc633081e20b40df810d17be58e4553892517522fb44b785bd1bae238c428851b04012c9643184f7140a281cb0f84a7091a103c0868175097a17dc5ef9639177a2a9c5f684cf0ada1d7c81787590d061f643fa959d1902207c19694a1087648d2553c5e9037e20dc54f44f7894e218c2468869275222fc460890f116a2a9c27b8e19164a588a27bd3a9118222d445f890f0bda05ec431840f105a21a40df85f72c462e7c03f8dcd09ee2d661da86ef272d2a9e24693a9118e274c253840f105a2a9c5ce8b5913ce1d0c42887e9286d2d662bb86e92752230445a88bf121e17b44318b590aa237e45928d1096b3375c4b7886326b637e40768b590b5d2e7624684a7154e4ea46eb896f118222d445f890f0bda05ec431840f105a06fc5ce856300fe4d6c5cf8d1a973b4ea446088b5117e)))) (q (q (ReplayFast.packedGroup 6 0x4b1c32e8324a05f09649a786ca9e4300ec7904b85a1e6441c15490d68b632e144318b7687631fec1d885ff0b613e3696e870325b20a727c3c521088d3e062c185a50b09313619c924a93d733bc4f58da48f9331343e44f678b1e0cca202c1c7080930e66128c39062a30ba627cc4d184d1f263e48c2894bf179452f4c4d989e31843e78c4c989f1f2c3e68c4e98433ec40878f3a8f931f246104e6d830e2682713c0b90382042a70fce1f21ad3886159914e8ce3199c3384e1fa1e60aac7d8478da5821e345b54e178d2e578a52fcad714be1f3c57c4af3aa4a38bc69387cf1c2d1e363e48af28c071e34301926b0ef249b23c6d26f24ea1e3493c498d931a524ca4891b2931b458c8c682a722a9209e409882692bf257c4c695a886b30d648b74e0d86862eb2705ce0b067a0d4c8b84e0ba2fa0d1c9114827901a49da0a9c1531fa6105c19944ad8846200441384ac9c1311fc2a680ed06ed381e41b869d29b92dce2ff83b9285d1b3e01b8689094216542318f890d9d2dc61d587fb07192dbe38e87151985053e028814e96db0ea411192869397106c10c8442928710942224215928621220a8c429043a061410a82131396171c0a84b6b96da2dcc5b5886316e12db65b88b6b10da2dbc0cd886f16d9380e12f943f2c4e0a020cec17d073606720c7c161072e063a700c69b049937ee18488ed19624f526fcc419053937de3fb885a932f552c2d689970a1217d49d3470f8b1a163c31186250e1d22b634a88ac9bb31a7c23c4dd389c212742304dcf8d3611ea456c595036e22b43eb4dcb8b2a06dc45687d28ad31df428f85689b830d141a490ea937f1ebc2c987e286b723442ca89be86af5134122433f86b60d5c6e08359067e42d21adcdcb06b646441a4917086b70d041ad917a9b9742048428343211537061ab90af068e43321abc35d06ae0d149194dbf98aa315c42f8c589b7730045ff885f17f921de43b961c9b7336e4433886d170d36e65bd885f16f136de3bf94689b6b1df4a344dab9b56010c02390c29b57421402291869b3f1a5c1ae8043048936463468244982b0dac60a48e791be239c004c25900120a3a6c7c76325a6513a6c5c5f12535361e31a855d26c531a620380e303f120962128c68831f20940c74d8582e2088c0dd4d5d9aba4edc2c34b9d84462e726bdc02b003a03926bac6a9274d35762fd85869aaf1a7440b87de9aab31ec6b44bf190da2fc2631cc6310c631826a9c86d14f935065458a7315ce2ba452984851425344e4358d969a1f314c4358c5699fb354c6c38d0f0202382262dcc6118aa21bc62d4c9f9aca31ee436886b1ac131be6b48d6310de35ba5f8c87118b904965f88124982b0c5c45d942b0cbe08ba609c68b0942021c89b8460981b00ac014801f044a1232605c86d10be21ac7134bf9a24243dc1e1911697ef08740c287f7139505460da81b100d2012c0a84bef90ce21b46984bed89f60b8a5f4c7b9065d2f860df817f081608125efc0dd2bb5088611093f6829f07740a74bdd80be00d4087808297b71a2c95f8bd988c22f3e49488d6940b1a644658929140a09125e6d0dd054243e257ac11b1e7d2bb657a8aec910f221c14e4bc18e160a725d6cbad22f648cc1a5922a975b2eb48c8833924a52eb619b833f23052e760d681b502de173c2ea818728692da632881c116392d9e21188010bee51625b2c5ff103d2d863f294e30fbd2c9e05380cc964b018c12c4affa1060d248c14afb8382084257acaf515f60ad415b902695f72bd480182c11ab92bd616182c505723fe2576caed15ea3f241638d5c95eb0af4b1f4aeda2d63f6415d918c959743ac835859521c12b1e3f8837a9587530c3d24aa78f6e56343f24a9f8b16163c3f24a098aa2181c2d7864b92de192a502c16108c527ce00c801707a60b2414e89b98cee0cca4d1c0350d0e139c4cfc4a108c125e6166954492cf0ed4224495fa16e43041ac9082906f0edc97f48279ece215a0d0c22303411ffe083953c8dbb06243fd86dc8fcf12dc28a475f90021dcc5b347598fee51720dcc22303711b761d895048db31b8c36c89ac8c97080c10085b3104d16c6970881f0d3a2faa25ec1a31bae37620dcc64b0246068425e85510ac6159c0dc44bd8246192c25e81a10b622fb20dccbdb03722fa22d8c19b10de2fa225ec1a10fee16ec4b7935b01da048c0ba86430b6212f40df820110fe16bc3a1885b084610ec36e8bdd17ee06e44378bf28dbb1fdc2fb88230dde2f7c5e08101176512f65eb8bcf0c6e21bc4928bd3097a2f322d8d35b0fee102442b885b105e1d0c36e81bf0b5e07f42d986550c6e2fdc5028a070b7a245a2d7c8c30b5e25242d8852a8dbb4d6c4fa89f317ae2f3c2de88f510de2f4a2ddc0ed1bae068c2dd840910b61d0c6a0464b8446048c1b0817517aa0684604864b084e2c0c0b1464b86c220045e381011775058e4378c02824706540d081230fee51740b1460ba796208a2dec7db0bee267a091c195024516a67948aec817b18ac05e456b884e4c82293c5e128ed14361129292831f178c0c740918bfa024226ad3172629124e2a6860a891b2054249435f9002508a0b1c1a1024617b4321848d02c6375c4b784d506be17ec3fb864f084e216c42b876f0c5218b441785270a7e159c5628ac3122e11a47f6850c8a4f19549ad86371bf2) (q (ReplayFast.packedGroup 6 0x4c2a129cb8505462f3203dc16903da01ea0b4ce79054239c203dc1e702d21a9403d90e10542442a0b4d06f054241aa03dc6a30d361a1414f804500f6445486b910f06ba05a479d8e1709420d6a0b4c35d0092039400f8d9f0b2a011446788d1115624640b481b7032a1244051407b853e1cf4351869b0d0a19ac15090e521d6094c79b804901ca02cc03d80270692251486c4253808a1ddc25081b71232262ca10407b853e079caa586a50d460a845658b6b21d61a6c872873d0eee1a14335866901ca02cc05280b120760464871879f21d2202c37d86b300f61b2c86c898507ae25a43308838845b0604a59829f050e39d487990d5056a43e40f381ed03b641b402193330e7e1a1434d86a30d4a43f488090fb06ba165412288cf11a222ac48c8169036e065424884a126f23ce20c0c0ad050d01ee3d88695089608b4022814b0b2a059c5b588a5115e4bd445d88730cca24c440e8293045e060412987f3090614140db87d3078617bc03d85590d8e12a449c88ff101a0dea143c29f0ed21c1c38d876d1d163a2487f822d05460a8489790e703ce07b4029907901660394a4280270162450ca9f87e7208e4f1c88e913f02961ec41a4844b0d2a16540228b6b02ce045445288af1e8622ec498881d04ee0c9c0db87d322820a1c36386648edb0a7c15e82b9054e435473b90f91cea014c0f381ed01ca41b40598027290a54fc880868f0fce43d43b683490e3a510467f86ad0b2a43ea3f3c3d70f7e0cca3b6d06d2a7e44044d793c721f51c6e14f87690e0e43cc8888e7b1cf20ab415890d7220e014c0f381ed01ca41bc05980270eda1f9c38d8990935f1654440c045110126460299441290a19ac3569115221616540228881220625161eb83329103052c3d8834911011f9e0f3906f00a62514a2094850cd61ab488a83332216440c2ca80450f620d244c8476d83ce0a7c38e89450eda41bc0299441290a1c9c3f3476d83ce41bc0299441290a0e9c35691152a7e441488583550ed925160f3906f00a60f5ca2094850fcf440c35691152a7e442c1a4876d8b2a33fa3b4c769057e0acc8794769a1fe0a9488847079f623efc1538fae88eb543c23a46c58bf62d62357c64103e1194ea8488568bfb4dfc051804903e1125e02d84968a4f17fc29344eb88fe132caff84ea8b37109c223459788fe1534295454b90c62cea293c3b90369137e2129338899318cc31b8d1a890f1fdc9c644678ee650442334221884e0edc2ff9456833305844d840fd8e0e136a06cc0fd0331022e6b58d6101162d0c112886d1ad203640bcc3b5088d03666b58d6110c6109c6b6408b811635aa04ac9e705f24aa2045c08b012a35b2045c4271ad60364617808b178a05ec04a8d6d02f2356c5e28ce31ebe179c1ca951700fe35a469f87f729a505e63208a7514ee193c63d8d690bee1fdc6fb817910ae1db4316854b135a25d434f881a82f303646178d5101da022c5e2817b0e8237dc6b08d350e8617b49c181bf0ca503660458bc514ea29dc10c8d6101b24a2c2e481790bb635ac671886310da35b46b492bb1bee20bc8438b43044223f46ad422194ea29dc3e78f5f0bce121c1ca807700fe14fc9c188231a7e26bc34f87688387199c35e87e51035036621480d8811735842648d5b0386351c1108d3f08ae022c2c38b430aba088c89e93ef2b323eec20380c71909088626f8c2f030a22f41108d6c89bf070c6a3808b168615742648d5b09be056c6258ce30f9e35aa26fc4c91ab6070c6a3808b168615749ad897112de17f42f082230122137c30d8d6b0a4e01942cb80d501be54ac0c181b1076e35522cbc22300ca35ac0e18d4714ea29dc64290ad0e7a57641db912f035a06c41fb8049030634d420c93868a4f35ac0e18d4701162d0c11181ed080e55dc64295d9018e3efa26fc1c31a8e13246ad86390b12088c3578d3519c635aca07882b118a1b4c31c87cf07ea165c26f8848899356840e1c08b1686088c0e1817119f2573c22a8d3f1ac217a42b18d6b10c621b431b8d6d1ad219541db94ef12e606b4362893b2691070e11181c3080e567a0e1c6431ac2070c6178d6b10da35a44318d6d0fee381c3a08d3529de53743278a7514ee149c26487e50c5618b433b859b26d61f9a293c5ff076e088c07080d7128a2a7c3f28e6d0f724ab4466950a8443218c6b540f58c8631a2045ca7514ee022c11080f48387061445e80d99ada35ac04ac8631ac1022e8568d471ac2088c53a8a77076e022c0e186411ab6484c293408b8bfe034c06c894501160254466894f830610824a2d35f0369149e2ff83b70bc218e46428d6b2bb2218c6b68741264e34d43e183f7105621244e4894528f2165c0ad845727e634fa0e1c22314ea29dc67181c303ea07c470883f10806101c0ad8d5b1a6a35acaec863910561f3c42489c9128a149c6b041c394ea29dc315862d0386071404a90ad0b370edc2ff8b9c81eb088c53a8a770c86143406e8d351ac203d461790ad076e17fc264862b0c5a070c0e28095173913262ff83b71ab617843198ce3044616240f8815b1ad61f3c2cd8863129e35b4a07864f264e1fdc2648e07153e1f94857c7b70c5d03d606e8643038203d40f850ad9ad235844368d6aa1070edc9e18b64880b190c2025081846e08cc1c4499f8d16267a004c6b90df60022192c31725ea) (ReplayFast.packedGroup 6 0x1fdc6fb89f110ad083e10786010446166a110c7f70441083e300820f086656cc84087d71456332c3e58c728faf180421990812b6621bc4368cd3145e1f2e5b38f86841f1804107886f10da109c48e819b0f961f5c2cd84410a42077c4ac491d884e18046698ba7190a28b451787f70e8205f4a2b945d192a17ec2fb8cb9194a1484661854926023cbc60c420f8c0228a4515820f199631cc21387f728ae17dc7c3420f974a320c1078c17033631fc4d3420f8eca10d448e88590bb618b410c820e934f2c6c6498ba5190628ac5148601037e102c0cd8ccd0be6109c2cd8521138e26c24c8c5910b16189c0f94945809605da3c1c4110fe205f441683150f0523f610c842511f924b618a81bf07ea4bc2459c429116522b628b93ba8faf28a4518886d14691f2e5158a3710da28ca109c2130422176c3168f828f0706fc3e546018c021f5c1da8c730f0628ac5148ccb002615ac3b288a59606186c49b87a50b8e2aea3c1c3b518e61f5c4568cd500f20e9c4528b1b0f0522960098a35146e180445248ad876a31cc3eb886d19a62c6c1da886d074e004c03c8a33146218043c188a5843223f23ebc3b512111e0e3c18c87192e306c0808cd88f071e0c6418c1719261214667478390da32643c18c888fa318d432a47cb9e664bc23c1c8f9183918061da860119b201e41d38425084e10646448c1d11f2526a300c4270c011da634d879d0e711c4e02f84a10106527436846c98d16126c3c184611f121b22383c4fd1f09141634f93a682cb1adc031902e806f065c01b8084808b01140b282b3054e229414f85048dbf1adc366934f258d141628290d687ff01541ff80b28a0b442c36f8fb0808b059415982a7114a0a7c02290d71f62272488740458e0e059415982a7114a011425087130a0a435c1398f3a8e27079c7d846cf8bf225d2282c165054e41bc45281650a0a0a9c86b4505808a126c250869102ca0acc15387110f9644542ca8fb11e7644348828139101e0d54134828721de137435b8505125a2464389898b0fae1c5c365448386ce0cc2022c70702ca0acc15388a5053e011432f86b721ae3ec4877805304ce09a4a4291051e76445424183550fa10116383816505660a9c452829f0ed2435c7d8804521de014c79d8267290a441488a880f0d9e1f460f3906e8ed3141c383816505660a9c4528f3b008b0a7c86b8fb1009a09cca42910503ce4454837880f06aa0112383c165054e0ac488345078d6e128401d869117b64afc38c9350808b011434881b7115a372c48c87170cbe262c3644483901e1a4401d848308c21c7438c87d1134e1b42241c92d12321c4c4c587d10e2e1b420b2c9910a0e43dc4a290fb114a435438882731e721da40b284830e0d141e2838991a1f20af48794507914a43544a290fb0d22141c2488711053e1da4879870700a6521488094410d4243f43c7880f0da2261c4948483036f01140db4945914a4354457c29f138922460a58c148d1f18fc24b45078e221da438390f3057a43e40f3829f114a435438887690e0e014c4578f3920da059487d92fd2c0e141caee4165806e0a7c45290d50e221da4383805321e65214880868f128a24b448c89311156262c448899121ee065c1aa8165094243f44e4c6a128812646133827521da43f435b84a10f1e1b324a2c037053e229486a87110ed21c1c029948522021a3c0db84a125e643f2457c8a521aa1c4414f804d04ee43f4343876921e61c1c3c782bd21f25214880826904e643b487b86b7101e1b2c4c28987062e24a4592903d025601a414380a329fa079c26e960720da141487d48a585720ab4879481d8d6e018c9ab47f389661f4e23a80a282cb021400581648f970a7c35594410f631da4383476da1aa439c15890dc8e37015423b92e725a11b1e36382c32c1d1b1e87f82a9225d19964c3898b140a223c04246618d6e40ba241c1e720d90f5eac492c303e10ebe027941486f70dec86a82c121f10dee15782ab21b9094e33b87e482d31aac14f85f7260e190418c407baace1cfa01ec29f050e01ec01e83270d4e05a44d5803300b601341bd82a520da43ec79c811b04a644042ca953f16d5094e353873d0e7e1ddc33b95670fca2014375859304a643f21bdc07b007a0c9c0b4804d00b600cc14386a7053e3ee478b837b1f861cf439f87770cee559c3f288050dd6164c1298fbc86f701ec01e832702d2013478b805b1f720a7c14386a713563e5c2ca837b16d60c140908fbb075e345c00983551f690ebe3cf87a31f823ef4359880b0d9d0dee3e1835b8d4e26aca9f4327864e3ebc1508fac864f0adc15290d482d30a7caa28286807b01ec143829f21e63ec415590d702d200f402d9544807b0a7c15590d70d4e26ac837803d0e7a1cfc19391150cee442c2ca864116d6031c6ef930719fe00641a483550f96440c8828ddd075e0cc2193c6770eee5214ab387e500b6013440286eb0b26442c79d910f04a71a2c2508463045b3e243684181935606020b4cfb10556435c14f86a7135607c439e873f0cee1bf48898169030352143f28b610b3e0c620b4cfb10556435c14f9545222a3ec415590d7053e1a9c4d5953f0eee41bc00a805b009a442c79d859516d6031c610811d0a0a40fc88689271c4e1e8c4b485192532443a03dc287053e0604a59822d02d2094c0f681db00f6))) (q (ReplayFast.packedGroup 6 0x25bc3e88f2913d22bbca7b8abc978b08945e24c15843a27e45e6c863140d2f165d389e097573ca44f14ba790c627a25d2c6790cfa1a0433a866d142b3ca450a4b2b884e1102557cb2b22ca455c1528fd0843b0edc1dd867d0bfe113c33c866d044633e410e87e529ba20e42a78a6f263a532a2a7c5d3103d08762a786eb043a153c55783b7077600bc33e8367066a19e434086750cda2e9413b8ba71e52295a5d3c31506b12e96557822321050d665d68b8506b2382a5c2cbad069e382a557c44f19f219f433687e494df114c2c68a0d83b24cba2a7c44f19f20edc33e866d0fca093210ec5b9043a107c33c867d0d0219d43368a7313b62e14560855108120074017802b004a2abc537864b084a283210ec3b70b720eec560801d005e00ac012854f14e6276c2a88ba527c22abc10e8a8114de2834207864a974b0eec5d2854f876e19f401781890ff6153a5d2c6790cfa1a0433a866d170b3ca40454b6786a2445a5acc01d005e00ac0128a1892930074017802b004a230e4318a188b730edc1b145b582f616d2295c8c713a6230c4a48745081e16e42954b439e522b8a3e8c5430fa12b362be8c90959316140024ac580fe2a8a3b6c9a919420cec1a291828d8f1b1c3b64ac18cfa2b3456086790d0219d43368f2915922b12567c67d0d0219b433c86751e512b26431886d159e066c5644b2d8dea1a4c39092df24fd2cae59582b7055646d2595cffb05423fa2092c1250ca91d4e20183e68ea31d4432e875295970b148b049e782f6279a55dc86d15d529de2e985cd03ca07549994a758e6254c251cc689094206da51bc6ab17d524e617684408eab1bec3aa49338c8607d22dfc1111e2d16267fb8fcd05423f92275c54108fe162431c84571266256c2df893d127225242754a35865a2fa4959498384561ae44c14a2da0ea42fa4acc6eb0f5902ce31784f30165200621188010756256442b4435886a4c42106c17d062a083210dc3a927f506160c2821b1e9917be03f85ef02f64e7c4098a2c89d757e403b84ea946318344ae4a2f8be23dc2516c0ed0a9a11fc0bd937d1b150c6618c948493cf17c403f939e925b08cc118827c9213175c3fa938490ff15745d447e98976161a300c17f1259054651689e7199e05446688861199624243f48601275e1bac43f827d290e4fb2516c9e7199e05446688861199624243f4860127be4ebc37587f510fe4fb422382f50f4a1a8c0b887e49457107c223487f84461fa2325c0ed10fe181c3254a298ff21b544114a0f8ff21fd451649e793ce28d451b8151145624243f4860127be4ebc37587f90fea28b450785771461283e4f386010fd205444848a2b27be28dc51a93af0dd61fe43fa8a2d141e15b465e82230c0217fc9ef85db13e22cac3fd8c890fea1bac9d794cb088e521c7e9841904fa15cc63b8c9905e6307418a9040941f279c30087e902a224242ff8a2b27be176c4f88a37146a4ebc37587f90fea28b42eb857f0446532c0da808f0ece283c46649e782a228ac3f489090c02218c31b8a3b1472279c9ef93af0dd61fec3fc87f5191628b429f8a2f0f4a1a8c3418729146232ac2f48a289463176c94880a104ba4aba517c15110c6279c60f89090fd228ac9ef87fb191605fc3fa86eb0c024ebc51c8a3b0c6e28bc33486a90d5658d4948809b19561d9c5968999197d28be0a88a2b10c628ec51c89090fd24f7c3fa94c2945b1eb4a1e87aa9453307c300865512de375c9dd8c111935087610e85728fd3054451487e9145728ac431886f19ad28ae66e886919a91fa60a88a290fd231e44318c768fd3054451487e9121127be11284488fd318049d786eb13de28bc3f489e71c0628aa3f4c601275e1f0c37587e9145928be3008c10945b218c60e8601193228b40df840f0ff653ec41185f7198d28b62f68a2b10c632646448c1d0f070e5c3c14a2b99ba326c6458101183d28a60a889090c0233446678ba51052218466589e7182e05ec9d786eb18e230447018c93190655d40df83f5062a1fc41cb92f093cf18043f4c2190ae71094223454f86660e32290c21f088d083e113844883334b7c12141519452279c1078a35146e18040cc8cd528361fdc0a88b2b0a423074214821f2602515a290c19919aa054459585212836153c2b08cbd0ae632a2290c19919aa506c3a08c99146a28dc2c9935b12de375c9dd8c89084618041108f8682a3066466a941b0fee164c2b38151183a4d6c4b785bb28ba32f20a8ca35146e180421481511f0d06662c98a2b0a4206644598c1c833328ac5d58199165656cc644817d0c0228b43f487ed0cc6336464c88e5081606fc65487d78ac62ea20ccc59314562eacad98c890bc218043eb8409083a10a464c8c1d037e31dc1cb8198945756cc5158c89146a28dc300815129ba307466c87ed145a2cac113859a945b28b458d8c98945b05fc2f085890c8a102c0df93bb175223042a8855d12ba32f49c78cb48faf111c3eb85209457164c0cd87e093cf083c6638a35146e18044f38cd90fee17dc19588230fb6109c3e549e7841e180451589e7183928ae514860106c2166a514c20f199d267e01d899e93e3089c9e6435f8846554c3ae835e93cf10a44e4c219088d271e3e7816127360e5c92249a7904617dc3f249598fee17ec36c8822923b1f942fb86db10451f5e11384468f97) (q (ReplayFast.packedGroup 6 0xac0858ac106de007406c8405014613b427780ed1e4a01fc5548863155913be4a48a1e89db0dbc06c8175143e218c295440586de19e433e86810cea19b4276840502ea2852202c67906de03642768643038e0094215802b02162b0400e84530b1a19b42028ba501da12b4a368a270c5e1ce4823804507b64114161930720750dbe10e86790cfa1a0433a866d06c610ac10e89df003a163401284ed1506190c1b789f5014601fc27786510382086445994ea89df08744ef8ac1005600940858a1101da06e4792436f958208744ef8551089e00ac01283b709be33e4111810b14222a1ca3680ed0c9618cca6f904313320dbc53644ed8aee324225ec21d0cf219f434086750cda0d8a218c4271bed10ae286821d0cfa1a0433686790cea53dc1b1cf29151d085e31f94e2830b29fc4318a80813b0d8c10e8a93030a285c04e8217080a13ba0c2c09d06c6087454986790cda0614a7b94e9080a1ce20c2c09d043a2a4c0ba8ae681b320cc32784530b1a071ca12409d86c6087454986790cfa1a0433a866d01b2061450b842b154a02742d4442b95822ae410e8a93085620cc2b5861288572b9c57e85e908fe132c32387d112de25cc6eb81a322364f8c0738743085629ec0bf87f114624a2206ccab906c62b9c1128a03158217b43e88973116a25c449e85430c6a132c1b1821d1526100c06c8a17083210fc1ca932302b6449c0328af91466030c276436386c62b0410e8a9308622b9a256c17b01da15442d7852888632794501843115fa218c57c4431838e15443278833163a2be4318864326c62ae44b884cb127a54b491b8a3286c7279410e8a931582113c0178363142e2b9c2a88cf915ae4d6c4b784bd0c0e1d0c2048b6d14f6104457e84310806511c6534363843a53e4549421d86c6087457c8ae70fda12b450b82191166218c57e44ad8fda0d8c10e8ae715f22b04227802f037e218c57e88c3140633e42a484ad15ae29ec20589db82fe2ea2461c7ed043a0d8c57c8ae70c6e2b042f688c314f64eec6eb896f0caa1f442a88ab929ee2792461c363043a2b9c57c87ed10c656cc57e47ed86c60874309c6790cfa1a0433a866d0b5115262a8854913ca027455244eb90be2baa1e6c86d13d10d8e3f68ae910560d8c4fc84eb118606fc0fd8ac10c8e217c5758aa1267e231c1e68ab5099618f42da861313c208942138e84879b0eec33c802b004a0f34a7b829d02161d94213830093b3101c14e47ed8fda230c4368a7f11f2299a3f6c4eb10da219cad98b0089d7531c57184858cf219f434086750cda1fb21b1c21d09d60d8c1d48485118607ec1dd86790cfa1a0433a866d1a821fb64368f2915dd13ae24288c303f60874560802b004a042c111844f19f24fe452f84eb0c1303b482444eba98e278a242c8c3043a2b040178a1914de12141d48363095a27b2242c3bb03f62a8c27589db13b212144f444eb8bd6088c2278cf929ee027430486470fda05fc5228485157a2b642758aa8948b191c5258a4709d62912551c02f15d63504256c3a909592a8620595b314e529be01288c303f600ac086810b043a2b040768223089e33e49fc8a5f20912866433885f15d1230e4618a13942621b450d48c3843a137c7c581c10ca20eec2c68a1914de53ac3208013118529be10c88bd0852172422394ed0025286610c88b91363525c42f8aba926b219c58048ffa3a646e415a9158918719f433687dd077600bc19a801d080e4c1cb1b876d126a294a3f5c01306c51b1e2fa83208c1321b453f43cd8c86113c22980e30fd5087630483cd043a066c46146098d8e043410e801d004a23fc05183cd158218242a886790cfa1a0433a866d03363ca4086858516ae2a8a461c6790cfa1a0433a866d118523fea3083cc91e317eca294609879a1fdc33c867d0d0219d43368609286e2d0a304c6c7021a0f34560821d13f2007401280a31542153403f819b159114ae0d08a1a8957281c03f8aa8879b2b0410e86c715b620b41dd844f0cf219f4304883910c627e452983cd0c6218ec5b48ad3142617dc2d3817b01da0404aeb815b14e6230445a8a2f154223c457185530a550f3610e89f9105a1b1c56086790cfa1a0433a866d1e522b8c1e68a13037e103c0bd81012bae29cc45f88c111e2243c45a8aa10be212aa1e6c3f516d23e2c3208a7315a64d741cb83150f9e05841e6460995d200bc1dd867d06662b0410e86c715b6043422786790056009441c8a67140e17b447f86310c1218d43198b69157a2b640858b590342538c20780ed28da41040ad8a6f13620cdc82248ff8bda154400e802f005600949b184f712de286447f8f8b14fe1fc4206820c95b7282c5758a6b160215441dd86790cfa18dc41c936312de25c46eb86d327362b6c3208b69143e26a60df955a91873ca44fd46c791861b1c4f686790cfa1a0433a866d03362eaa363c8c3182a0ed49098b010cfa0eec33c8839044a19b451d84ef0e7e2afc38e8a3b077619e4015829d003a19f4017866d066629ac983907520f23a2c53786c68edb1db44d4833d068e2bfa60ac225084e05e25e2c96f0fa1230e5e28c15174e0074017802b004a421c4614c15978a27848438a12978b30545e28c1b182e2ba40808a529837305c5394bc5978a30661d58a2a982f103c0df8ac10cf219f434086750cda17b4431933f1bae) (ReplayFast.packedGroup 6 0x28f40bb8c67034a023c8ee48bb9cce195e0ef8e7484b7096c3428697153e3b42117c251072a162c2e685cf0722197c11788d71196195c34c86931d8e3b349418e4f26960adc75c4657845e235c46585cd072a173c12883910cbe096e1228043007e399c72781dd1ce908be2e683950b9e09441c8865f1d8a0db42c5822f11762324501936704b63b2c32b8245008e00e476384b71c71280e2c5800100c209146c88e390d323b2c25b8ec68cbf0ce4b148ebc845f3b141b682571d8a0db432f8a031d7a08bc0058254940717341ca85cf04a20e44b1449f9809216342c880b12bd527d62e095508ad3045c270856893e31ae49ea96050e9d27b6151902693d30a7c15389ab1f350b1e4f482c71fc20ac47fc42c7858e0acc8d949e9a00646f4157920893cb57b4a6482a523992786af691fc93bf277c15b82bf054a456a4efc9d91fb20a847f749d9854e0ae47e349cb856e0afc75549c986a631324d9c6a3153d26be2b185671b5d26662c5953a92bf248c1e7876c929b178c975455f929a157c2ad8b52929b2d3c2b38dac9247257c49192ef210a0d4c866435986b2382c5d649499a0633dc2ac8b3686b338341ac48e19a3e238469049358a22161a491c95f25de0d2c1a7908a923b090c44a9264851f1bec14748d58df602a4147d44926260a3a461c3e129c915a63b4849d125625342b448b3aa1a3ff22c4c58911664584152915291670adc15591b0864f0c9c70f47ed8fda48643c5921c8fdb1dec3c092168fd71a1c359838127021b323eec03b17b51f4601d8c128be7010c5024549808e15220cec5f303391a5634a89ae86df17c41b742138852084a3d3c40313951da63488dd28e8b0adc91c46098b2218222f4c6990bd102ae15380aa8e1b0b3463e46e78dfa1da2333c0771e4106de34a81b68c971ed46ab40bd8c4602f2323c2d12bdd18ce060870c8b7b18fc2de40ef8e8e03ba26ac07d09a918c632389228c270054ac246118c7e5772306c58d29d518262e795028bd3011c23245e584fa06ac13f45b98cce19cc3fc891c8b5f039c1428f4085cb2bb4172459da11e0aac7ce42e585ca05422a4c6990b3a090a055c0ab28d50f561ea81572555150e69594708a470ae415f8fac8a4347ac8b982b72019143631f933a89df460415f8fcc89d71c0c97642538cd2094a263d07f1f32422415f8150890b131c5838bfb0abe2f8a217c235002e00ac05d81ee851710941458235021201f447e8013088d0f367d08fab067a3e7a1cec69324fd0a2e2128afa843b0d145b3420386d22eba0ddc309263e095a06cc63f19b501f610e807d0376036410184eb15d1080e06c886d126906ee217821d040601f4402828b06c20f340dd94ed02b617d454e886d157a281c533863526c63c8c1ce43cd80fa0a2c10e84850cfa01f4402866d0fba080c145836103f62b040158025021613bc30483cc89df179403e428b843a100c03e867d005e2ba442f8aeb083a0a2c4d9442f843a36143f5842e890b21b443388d5160110be10e820303f601f4560802b004a042c217867d100a19b46c287dd04461794304442f93d221b44f0436f8a9a1b9a1b1c2a52395087603e821d151621b454b4203843a0d8c5458363040601f4574821910be3d54575436380fa21b410e8a9700fa219c4368b0100fa54e43b284848407284c03e409d876627c203ec09d00fa087444f8a8a8347042c1814185808a444203ec09d030a01f41018363043a2a6c21481a2840708741018863152d080e04e8185040601f21b1c42f2621080e20d81a3876a148203ec36f0cf219f434086750cda01f40d18f29156d068e04e818500fa19e433e86810cea19b479481a3043a1d0454741a395822e9410e8acf151e2bc40d185b913f5068e2a186350c8e17b40bd936312de375c47181a30116104494487f104061834308852312b5068e1d584190806546203ec09d043a01f444f8a1080fb2b0410e809d06de06141b1819b159a068c03e8a828347191c23f85e9097a2a1454d87d112de375c0d194d501ce16e44fa817b09de102420f933f14da18343f8895a89df19e4015830113b204a225ec403080b08944b34363959a0874560874300fa2a1454185e927c6068c5e2418586de027410e8ac10056009420284bd02160d8c2868549030a2a1454b8a110c6a218c2d741858e821d0c56084ef095a28242018c110f4e0edc0c28411141515262a4889f152d152628688630a9116be2a88a8515361fdc2dd896f1b0e24944fa8a830dd220da2a4c54903362a6a2a4c4190b5e007433c866d0a920c0414f871d018e550439f8f948b5f2a143a08abe8a93066c1808a9b052a28ea286c0ed0a9228421b1c21d0cf219f434086750cda0d8c2c180250056042c56084050cf219d43a087750a1a03b45d2450d8aa219e433e86810cea19b48348f290b5e2bc225ec09d097a106c1da89c8897b12f410e8a96897b143425e850d0e8221bc295c86315e114a62fd84c28a1b143410e82191166218c54d442b8432250a202c21d13be1d045d389ec86df0274215840513d210ac1b7874110c627b2202c09d06de101429581750a5116be3a2886315dd14a6294836f0a9325243a08a1e8a570dbc1db928c8a5353e41b74405813a10141b780d9179a282a202c09d06de1014286c4030432106c22244ed8dd64d02202c0250856)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b2c71c811b006a0222066ce4f00163a3c2e685cf072a0e3c06682691c71013e75e8ec100163a3c2e685cf009e38e40678ebf071e0cdc13581a4819f002c74780ad1d9a0d9c75c8275070a3b2c759878f0d0e0e9403086b726a24d9a025c58f0b220ccc75e8ec100163a3c2c5804b1c9e014c0d5833706820d0c75f8e67019e3b420d5c58f0b220ccc75e804b1c9e013c0058e8f1d8206ac75f8275034906ae760804f00163a3c0568ecd034a09ac759836b1086339a0d2ce391d72002c74780ad1d9a0af476583a5026a31ac1258a9f19f6211c76841358b16172c2e084c3098a13f4acd404f9d723b040058e8f015a3b3415e82771d961e3c0278ebf04d23acc35b836b0375013e00582731d1d012e2c7859106663af4760800b1d1e013c71c826904e63acc75f836b066e030c75c8ec10576189c30b804b03ed013e0058e8f009e3acc13380cd80ee030c0058e8f0c4e185c0fb82310c4a188c2c6858b0b22185c2e08057173a05da027c0351d72046c76082bb0186163c2c883331d7a013c1b580cd1d7d033e0bb83b928e5033603b800b1d1e162c2e585c1019a033cacd92f9138a2fb426240cf9d961adc0308ec70942020c444831704b1033600582751d1d013e0058e8f01123b2c027809d84ea3afa044c06100163a3c2c5936711ba223c041849109424be4763404f80163a3c2c585910b9e170419b8c67165e092404e8177175e065c733400b8b1616440668ebf0112002c1178e668017033475f80890016397c02181351d96069446483172756096a005c00b1da2010c09a8ecb0112033c0668ebf0472091c73a81ab1d720694469896b009e01244fc939304661244759879702cd096e1368eb2848f04ac027c9b305c1002e067829f008604d4765868d06ba091c0058ec704b63acc09a8ecb0d6e022402788d312d6232418b80cf0472162c75c8b251cbe0fec23c84910966059c3cc8ec887f719bc35289f905c1096e04480cd04da3afa0b3c68d0d6e1b32005c0cf053e010c09a8ecb0d1a0d7412388cf1156232418b8089019a3afc2c785910b2a09b475981670016052c9b384831d7904d604480cd04f23afa044ceb91c7200e40668ebf034a2324469831712d604d476480891d9e5124759826f1d961a342519416811338e409a8ec9024200e40d288cb11d6033c14f80891d961e6418840899c7204d4764812100720694468888f0b161af4044825b0466006c75980610106124424e8dd91d8d022671c81351d9200e40d288d11232033c11c858b0b96170476682e10ed23b1c34f805508f2038c04441359c7200e40d288cb11d604d472f8115019e0a7c18341359c7217641fd8ecb08e61e842488531026a1612239ce390bb20fec2398eca8bb338e401c81a511a2223c1e78e5f0bb2393c08d808300c23acc30482f70d2d176671c8039034a234444783cf1cbe04bc32f8ecb0bb21a5c360c7a128fd1a5e7658e3908e711cc76745d9819e0a7c2ec465f80720694468888f079e397c469896b11920c5c34694171d9e0bdc32bd2bf1d65182675c80cf053e393c17b8ecf0f0a49221fdc0cf04720e941fd82e0826b04d473a45d989ba13f42a48ec688e700e40d288c9062e033475f944904de3aca1fdc58b0922128476384fb08e50696067829f019a3afc7a386970d1a3b440d28eca874b162c1fd422f835225120dbc4a10fb906962c7858b0d3a20643f140cf9d72054415b8e4f06963b0415a8150819b069475980cf1d823ae415a80cd036e232c475822f060d096e2c7858d0d3650e2117ceb9045e397c17b83090f123b3a117c11504e238e20dbceb9019e3b0415a822f10f209040db86931d99033675c80cf1d820ad411c80cd05be0542066c1b7019a39d20dbc58b008e00fc76392831c9d03360d28eb30c1238e40368eb9045e033c76082b51d961a3412088d312d64b544688899046616342c58591036e013c12d84b32c224a0c0188ec909ba393c052811f019906de3048e391d72033c76082b51d9608e476381b705ba05420dbc1a51d6601b475c822f019e3b0415a868d0482233c4858049026e077473381b70922028c0ca83a4836f3ae411780cf1d820ad4346824111a224640d28eb30466163c2c685d9036e3b3c76886c1287918261ca823900ee0a0a1fdc4910942128c76395e11d910f3e02f81150105096e027858b27ce4db423c8ed109ba1a944078ecd0f1e454436540cf845e06947598233072a08e42c6858b0b2217342e086571cce010c1e78e3900da39d475c82711d963644468889904b63b44410880f1a32165476381e1009e393c01882b7014a31d406782e109ba58421d2c81307490f3e32b8e67045e06947598233072a163c2c6858b0b9e170403b819703662ed412d8ed11b3e16544688ec7111e0f3c35f869f1d720fec34186091c9e046c15b80871732124439695968c133ae411c8ecd05720b845cc43fb8b1601546ec870709223b240908086879f3b441ca85cd0b823b2c410880f1775096e12d8e4f0697078473a425b93663b3411c80c3058a09561708150845f0d2c1a888bb1d8106961ca8251045e06941a583390cbe182476083cf1d79069612d822f034a0dac75e858f06ce164419a83cf1d820eec467891b1d720ad41fd41a584b6232418b822f04ae095435c80631d9e0be472f404b809616342c585910c2e) (ReplayFast.packedGroup 6 0x50a4a6c0b51bf118e631c894c942f114450b807c93db1d9c03e94c2869b52241a6902b054a476a1a6c2bb05463fca19bc34d066e42821a6d573066f0cdc1a6833b23d10cde8518337213d0b1e1638a85150e0a944f64a87950a475c15d8fee950b0af415f82a71fcd2846508907e95070d548754a178aea14da467ca17119d0e3e138838e95030134aa24a7fa3ce45bc15c922894f7011489141efa7b207ba467c8cf22c129be721881e94db52c431749df808a299c4ef911094cf011487f49df8542439a291c9df0a46439c15b8fbe93bf435cb058fb08fc7277c3f14a61809a09dca42824c94b70a9484f90ab067a4282525c2bf235d291e5239093239e0d248e04a47948e427419d91c8948f0d5419e9090948b0cf451d4a3da136423c15f8f9a947746fc7f982bf23c928e61539032946728cc15282b3215128ce7ce82a71f5128c64d5866b2b1127ceaa289e093cb249c4f9930693c327944f04a2d863225d2513ca2704d60e245118390944f1fec1268823144617245b843918ff64c741c847e38fc6289c1628e20944f3f241568fe0942f4f9450b4a199fb60a948ae4a17a2a60a9c8c04a1191560a9c8444a09941228447264a15857241d4aaa8a2c94270ae480983392035284650882b91dd60ce47794a119daa0ce47694a09a95e2824505cead057e3a52504c339058a3baa502cbc10c5d280e5018a0521420d148f34a0586a20ce484f4a03a2c242c483f489991323fea4fcc33d1d2d22ee0d588ba93470d44726499589de45824a2c2bf230124c672b8e9d056e3b52493c6690cd64d8414e491782c2245a48fc1bf268e4eea48dc6ab2881245e22b85552781242e1978b210cee009c14e48f5855a42a2467d28f236122ee1ea862e9157426c84782b920f9226e3b38c0e913340b415c8fd091230544445c305167521e6437874887cf0f9c48f83ec90432304481820c901f0ecc53081ac8fc7277c8b591bd0556400a3eec3e92af91f363e687dd23e60ce48b647dd86a60cf48af47d19fea0cf480347cda3fe45841a391e68f3317349588e428f1f4ebc50788228f0b0ed49e5824c8d2f1de4a34465f8d22010423046579116224c065428d806a0a32304c63f260517662fb85dc88bb01f422e877485af1a9c16b89aa8b9f0a9c08a80ab19920c2a0b1c16317f905364178831122e053224cc86f0931172e34f85ac8b833dfc41f8f7a8b230e5c045458d832e12122bcc233046a0bf2298c82f106223d40a6451b94b621b452744938926509a24cc86d1a4d120e4368b3887df17dc1f787db10350ef621183bc826b0e5c09a418d874e0632239c5c906d24c721fdd5f70f4a0fbe34f869d12e90ef61d48446874b34a44388d2c870b1a1c37a86cb29561d321b4c69d10450d2e09682e185ba0b56a47815085931a9c24c425b85be26340a842478a361cf20d5c5911ecd06962ff9330826b0c5491140cf907e1c82066c2350b1e16343819324813b0b240a8408986d6012e35c82568017002c747809d04ee002c747809d04e6012c0058e8f013a04d47688ecb1d7e203c75c85c10b9a20840668e4f01123b1c31186170d4e3b3428a82bf09ce092c659404b80163a3c025809d026a3b447658ebf101e17042e68821019a393c0448ec7009a188c30b930705ae09a47668515019e139c75e833d1a0904d62c7858b0b9a1704355827310461f8a066c34b009502260058e8f00961ab4044858b00163a3c97c809d0966566c02586230c2e144c16b89c4813b012c75c800b1d1e188c2c7858b0c2e38e40668ebf0356065404e8ecb034a04d416b8e4f1d9a046c3c782471d8e566c97c8513077215dc2bc947316fa2cdc5b587cd1da1091e27387d0813b002c74780cd013906ae0058e8f019a3afc13a81aa847324c444d80d08357002c747804b1c723ae476581351c9e046c0d2829f05ae3b34343878f03563b1c25089a309ce24644ca898b22a21b320d5c00b1d1e188c2c585910c2e566c97c805b0a2605dc2bb85791cce2c2459b816116d50696765813500163a3c71c85cb0b82271476384c3094206ac4d9958f1da2069473341ab9d8e393c75c86230c2e3b3428a82bf1939069671c800b1d1e033475f89c51d8e28e44938267062e195a09aceb91c72002c747804b019a3afc02982d5074a02b40f39307290a27141338ecd1cce1a147688ec71d661e3c51c86b71f121b32066ce390096002c74785cf0b820e540d58e670366065c0668ecb034a393c02982d5026a0e94a428bb306aa3b420d2c0cd1d9638e40058e8f00960e540d58e67032e17042e781b31d72162c2e5811b034a566c97c89c5098a0b5c2bb85791d9a1e3c58441a59d7238e408d80cd1d96002c747804b072a06ac73381970b82173c0d985cb1d8e130c3e884a109ce2ecc766835513663b42066ce3900163a3c02583950356399c0668e4f04d606920d5c58b0b22173c2e0805702ee077c0da41a59d66018401a8eb902360e540258197010222240678ebd06762242067c58f0b2217342e783332c620cc2066c00b1d1e1a84025808980a60b54983404b8c4e18942c7859100960fb41f784170661013e35b81ba80973b042c785910b9a173c1998ebd00963b141de804f1d7e0e3419b836919bd013e2c580128097163c2c8833300960d9c02780cd1d7e0e147598e4f1d72002c747827504e6)) (q (ReplayFast.packedGroup 6 0xe4442891c8eff1dfc0a88bdd17552ece6108bb3230e41348be803b17b12ece0a88c1b18292eae609914a8eff0a7c5f28c2f175646748d491ab0efe2eb25d5c61f04de2eac8b1918d231e1dfc5ed4bab8c3e2eac90190532412482c3bd8bcd00be187c9018bb3175f12442c34bab98422eac5d78bf69897077481b4c2f84b630bc622c2e9229530be14f861f0072247446588eb174e46748d491ab0efe0c22610c7930f1249e25f2cbe52296187c8c3803b22c61ddc12d82e904de41348be8bd980be04545ec830e97cb2f940a88bdd1825307e09d912e983b04ec8834c1b8072054408a82b9249e499434c830f11da28941228351182f43240ee912e982b414c15c90629827467415c91a8981f4174829906520c61a646db4bada33a452c8d4904f175a0e725fbd05d20a62fb64428242819f4824905920d0dea033a5e2d063178a20fc8334bb3848623444478039079e2ecc0424be5853e1ddc5ee919d229646a45f1c88507392f7612d826f29452f6e8b1918722fa413408a803b16e2017c5ecc8ed111a02040cb908503ba43725e6c13b208a2ebc8834bc5a0ca2cb48314bab80724994901905d0d262eaa5d9d1f5032e441c0ee90a2975f090c5d6c8cb11d62dc25d5c11526792e9e174825a819700d408780ca92ff1a640238061093a2f649df48978e0625fa065d3d5112e032a4c9c2b90d2636d44c78993062e28949df80011129195e01a80a70cae2f7232ec65d04b12e964cf8f890ef112c625892fc973b1a3435b8167130a261c18b88cb04b22e660008f46971f507c0018f468fd31e8c3f44b8d80761a2c1e7949d282d2e2e469896b0ef12e1627085488ab7156c4d7c55d135d239e35b86cd12d6239a302c12f0c0a161a3b4d4492c0a1da25b8c11506151de63bc941296bb196432e86cc969f0c5c04444eb814e044c5a7423980820afc273823909d51586054941e8ab715842ad951c969f126c271868b25c515865af8561169d2d6635293a68d774f0c9ef40678d76019c12c45578aae2d7222bce1508ae3722007c00f0c5d1c565c68b8f08ae2e2a078c7151c4a03c46f3471596b2332c38a8cae96df19ac97d4a118e1620e247ad101222a0a947e1442f885e55ea455ca1111560a8447a4b6d808a44ba5b4c4d125ba37e42544b6780924eca5acc7170e3a378a5abc5a126652d0e15f8fb4928b0adc4a246cf8bf2271418c86ce965f2cbc602871d17c92cbe38b871917cd2c9619c8ff4963b3f641a3901296030adc8c44aff881633a21d8cd25020236721c7d54d13ee0b7a10dc3b703121fec10d83b1071e4b8257acaf51f6d2bee7b7811b202d27667ae9205093a480a4c8cf5d021e414a484c6fb00c2207635c82592c0a1d323fcc29f05420a9486e94431f6d069e0d395348fd71de43f54601881618023b4c6b90e9d073e0e78c4e89af2a8c26b46978d0e1a5a2b4c03b0ad11d7615f89d88cbf0e545c246178c2e26421c3c039070d13ae273865e88e7176c23942d185a213aa3a2c03b0ed11c1e346874482e717e40b9461f80aa1c1a05ec61f01791d5e3ae87570ec601f43414665808619923e4c7f9121118064158600818b53dc06241818d5606022dfc68d103901ee351807a839f20143e441cd9976308408a85be81ef07340e780f704c20c0a559c51f13e12ac66e889011be105762288453052d05360a6815c9543440c88a834721ad14362fb881a82e705cc28648a39146054229bc53700f916ae4e285aa8dab1b543d54a0fa6661ce24f3ca751585252e3fc87f514e9021e368949d010d24ee119823104f51cd639a93ac8d930b7c55042558fc6095222dc6b30d9111664d693ce86db47d4900836d233906d62008440830f061c0da40f18e320542077c0f108b6116407748a396de1c6470c4597aa4e160a254c6290c560faa23fc24d0fea1f92093c5650be201fc07689e70f02159423f8597128e252c49d88a309521e5c09345318a62584a396c22529b110d608d9104852f14f403e42878aee56c2109ca0f049907ce396829705c5070e39987a48317062c6f08ddb10c6377a0c5cddb031635f43a081c28317062c6228aff1bba1fdc6ef83bb19fe04046a1842310ae20bc0c6418b9bb6062c0e1cafb1bb9062e21487f710ae20bc316861b17ee37dc5598ab1117a08642e4818b042607cc0e182f1080e26b46568fed086a0a1a57fcddb15f721b46ef45ef8a9a17ba144c235046e0a22578ca6910c6298a55ad0a123fe0d248f34aad955a2ad415a82b720552ad6662920c955b46448b682bb1fb523fe47f8ab505522ab255acab5231127265788adb05722722578c339067a2992575ce631d2e0d247574ae99d3239941a48eb095b73f2c8af82bf22f121f611383b327a11bde43e86f695b316243e68ad786720cf450c4ad3a0660d248094a3d946628f2567c22502892b3609d90dc95934c3c9d54ac180c21adca4f4abf8d12202c0b24abd9f3a3c6c0cb8ff68e2700ec3894a1788a6285a55dcf5323b22ae6a249198956f3c7c81494491fbd2ad647f82a322cd2ab68e982a124092aa65528aa905520ad48794aa9a1ae0a8c86a4aa5a1ba43e4150910695471144229853500f92a860a8898d931a2a8455182a3057a456a551d16b0562453a550c98d29260b0ca0c4a9d858e0542547c0b505392a1e3d282eb04f92a163d482f1160a) (q (ReplayFast.packedGroup 6 0x2048b192092416480c3498039240e12845d2403981020b94042920b09ba458c90486f50ef605141c3905309fa480c2258693007208a402f919d0d724f541ab88d71252259423287af0f8e164c483920c80bf02041728c1d05ca02142798501010213748b1920924161bd43bd8145070e0a5c82984fd2406112c35f84dd22c6482490586f50ef6051414f8ed91dba096c17280b501c20b9c636884f00be052c074429788a20a5a0a5c6690d3a0a7490692a5107e2e1a074c235182618bc13092ac80bf017c01c82291db23b7405a910703ba306c8518bc107ca47a41a2814b078e23244b4887301d21d421c3d2090ef60a4637a825b05d20e848ce41458d26497c1ce4081810a0b9427e84dd010205140a883cf0be60a448c59187070e4132148c2b9182a49cc1c39264828b0b9427e84dd053e051493a918f24ce12842a440819842021417284fd09ba0a440a885f3079e020482681150826452c20ad30f2891104e8c682e509fa461c34884f309ba1afc8c686f51d420544770825b05ca02d41738c6d109e0c3c47488eb12d225ec3a8871f0a3220fc03e91910d3a304c60d84448103054460a82e509fa054415c926509ba1a6408a805f02a20ae401c82e5061e23b4512892b111a0914232808102c2305a1e7c1510be6308429f825b079e463417486f50742452a1e7c1510be6308412d803905723c2478292650d320ba48d4944917ca235c4948461092a127ca2488db1242039c0a882e5016a0bb41d08c6d0de613343a3829d26e20eec4a38415082605fc1ba895c852352040424145853e308412d8145231a461c37a86910e46263c96a831711de51245b8914b05d241320a2c29f1842096c01c891d1192234c465831725aa23aca248b71181e051417491a8828b1a4c6db408585ca096c042814502a20a443018381240a458c904920b240e128c01c86930ef2261c4c58929111e1d1490180552a82043456080831756017c17490528703180c2f98381231a462c8c486f50d0e1acc2519417130a0c5c4b4944917560ba4826851f0e9d0e0601c82b924da49cc09084a30d1a505c560898b1756223c1e782e918290a463d2825b05ca0a448b1920b183a48243498039240e01dcaa0805100aa428c90184a10ef2261c46589291b3e118c90685931aba1f82148c15104b60b942f9838123160a448268387230e01545669540852346348c58687025e550402a91870942505c4c2831728920a421c0c15105ca096c15c92730702418c1c3926500aa307caa0438789422e321c0c68d057204bcaa0805100aa432493284a1282e1994030829185d22eaa0a2c08505ca096c14f8381184205143708c21053e15a41488c45053e1414936927309461a341c38599282d141614f8693073a234c4b582e9234e46942518778828b021414f838100ee4da40a2438185ca458c904920b240e1fb43498b2d073a20fc469920d12d61de424884a11aea480a0a2c29f010a1e941728145052249d4832918f070e017c08a803911a244c4447813b175e020a148cc2107024634831927316e20a441c3438198421bd4282918b209a1a1c3598b7111da23a4475839f12d225ec365874d10be0e02282cc210d260e7446988cb12d623ac5b89061178a1de424884a11aea41720a2c25b028a0ba48d5414598420a7c04282e50a0a0514939868d0d660e1c469896b282e08fc24884a124f635d49324505988a096a0a2c29f17c5021612d82e5010a051431981510a0a4814904920b0efa1bd455983a120a514161728085028a18cc0a88061184217cca2488dd111e141415c86f523122acc34f904c8a0b49b48c681210072020c248849d0a0a499234fc15104b61bd41d0463380c21ea4172829f0c6648148b1920924161df401c839d0dea1a4c59686b911922344469883f12d2246444792d5241a1d146da92030a0a097424890a3010600dc2ae854723ea1d2c40c885f1c4518ce0308c210ad249e4937918f024200e41ce88d11232223c3a2808324ce12442824569a892235c18b88cb11d20c2c0909189073a49b20a2c2e5010a01dc12d8633240a458c76e92092416467435f869f053e0ba482981450ad2480a34fc039240a0e744688919111e1d14901850509220ba4829805f022e020a319c2e5010a096c3bf815117560ba435f81511dc201dc172825b028a09bc5d94145954602d434f80550a0a4b446099541096a162c0a2863318351dfe610829f0efe2f745d64bcd8242045482f46e1a4f249bc370918e8eff0b94042825b053e3084174914b23524694370c0390d26048499e45f3a4f20ae48c740858efe018430f825b179a05447708bf722c6480c904920b0ef61bd4626905327aa27c446b88dd0a32223c03e86330dc2307401c95410b02014424890a30be60212370c0b50dae1b846098ed91836441a626cbf72412482c37a877b02a2096c1d0c6b905da51241d08c6c985f14643b44c1b83c6074c3174c13846a4ad45e04bf798422fdc60d9063182649e260dc1510572463c8268c13a89204549874bf7825e2f9428c857f0dda160a5f2c15104b62f9493c944911be25b43a882ed109e31b25f2c2b9231e2f6e37a8768979b018430f829f179a458c9058039123a232418b93be979b0a7c5ed879317992f6e93c918d289200e4479891c979b0a7c5e6918f17b34caca244bcd853e) (ReplayFast.packedGroup 6 0x1bd48b182e504b608d40259053156646740218271240d010e904920b0ef61a4c35980812406010c4c3823f0ef248342488d7480874824905877b0d26232c4bd8895019e010c12e90a2809701243bd8693025601a49568109240634dc0a5920709221fac3bc883f130e4834465825d112a010c851400385ca00e40008f5d00924824905877b0dea458c09c804b0006414c02f87a5240e0214036919d13e22e7428c84910b01021634987f30b0e480c2488b8b0485017e30f827124060e848ce404b8d26137427e87230332480a001c03900023d7403482e502720124904920b0ef6458c34987f32406090c46992d512d6033c0018587092212ec3bc92068007000401c8f5d05ca012409c806904b61fcc901844b22c64824349920b0dea1e9417484bb0d3a46749c986eb1306543c996400180720b9412d8c2100962a8c3d48001000602142f9805f1d4246240a28539209a046428f80dd16c5017e04285f304b60b9401c804b0f5200040018aa318420ae4783926d028a001c06e805e828b0a7c1728049046a01a432192ad05da31b442780e91c6624e4079c3b5181638c2074d2a52a9d021617280e90001001e936811920c5000e06f80e8800300e412d82e500020a7c1c380df026e437415c912e8003012c3d48c2100720b9412d8151000246347a280db0092463c37a9189010a413408c851f15662d7c5b1914b09c212d403687d3230d000602587a918420b940018007000249e4937906501e604dc89840f382321a4c5af84e124ce34dc93a9197235609b4928881316fa4cf4126804304ba432a000c04b0006001c1728c21029e000493691a920c61ae408c916880031bd407981671a6e0f1c44288950002010c0a2830b11da23a46588969277e1d3c28f904e82cf1bd45f691a315664172079c693234a417c03188850486225493080431a6e03ca0a7c41304b5051608c8c4b2089001e17280490f522a8c610825b046a04ac03492ad000e49e493782e9235604249338d3724ea05140a5c12b0092052a084c4e1170a2d7c2b18de2800f01a4172804904b608d455192ad02561ea46108ba7000e34dc084927323522e74248814ba726562c9f741098d261bd469b83c700d204ac05a8235110a2254000804301e60bb4084810b0a321d3c4b492cc821304240a78545211a431c0a2c491173903ce93591a5218a198412e880b24e1001e0a28bed24c9000e0258c2100723ddc7bd8f7d000e3c9c08c851f061623b44748a25113a2254000800301e5001e01c8c2100963ddc7bd8f7d000e2e9c7a5408189362e12003c6930dea08a435c8993110a138444a82411eea00040038043277e3cc446b825d12f625947bf87c50e41012e172808102960b94040850109e6308401c825b07020a7c7708167231a3d1402583cf04e20b9c8c58c6d04da1acc427917d10260e121e7cea1016a0c0c4618bc118364372025c25b05ca463427e91870d22112c37a8ea31d3e137417682e918da452c42783cf04561ae43a6918b133a266c1c28cb1259e25ec40888071016012c033871f06e20dcc20ac83b0f65059e172850109e613f4610825b05723c1c7bd9265009204e4023869902ce0d5c209c2e704da11021abcc151dc20a7c05a8bab06060d5c4618bc1053a02cc334867703ae4b0c5b0833e82cf096c17282b90272012427e926509ba0ba45d583cf24e6059c2489393076609f20b3c699008e11847c4816687fb01a42b6857702164ce49c9438185ca03a40404291a7aa4172040cc2100720b940409279231e17cc7be804902720e0483284130f4a49d41fe91ab2756235c465829087fb01b43f983fc8827187c1fecbed24cd0e06172803901023df409c825b0be6463c61082e923560ff42c38491097612cc93a92670702059a1fec03901023df412d87a5079f09e449c408180720b94040813b02723cfa040c03904b60b94040838782a2550402480df9e8a0ae47bd4081984200e414f8081231a3d1406f904d079e462c343839d22fa09b41c343cf84e20e1e6fd914a81bf02048c686f5053e308412d808585d2452c35c82ed230a213c184874d12da23ba040c29f184200e4172808501021e9406f838720c646a493993d5157e16fc46b912f24f6124446581dd1aea36ac48e4387910a0a46121889500860a441c384b30b0d0f1e35986b9234d037e172829f0102037c7bd92730d1a0e74136924e873b1acc40993190d620c2206fc0df053e2214121889500860e1c148826d096611d49d942919e62077479f40818c3e0a44040839d20c649941d0d3d511e6090a1cec61f110a090c44a83879b56077489442918c3e09c45f68f74810b0a7c610825b010a2e9c8d482ed24ba213c18488ed11d228946588969277e0ff45cc408584b60b9401c80df053e3084174814508aa021414843818b32090a148d1a31e9612cc23a9392828b0204042c885112a0004184931f277d02065f691a280730b9404280390f52020406e84dd22c6482490592050efa1bd40a28381052248221c0d209241648143be9053022e017a040c08505ca02040a5c5f301d3038c0a84081807202048c4918d0dea096c17280851842038c0a8838117ba452c55983a120990206172808501ba00e417280850f5230840718151057249b4090825b00be0ba420a91a880bf305429c94a88073021426e82e509fa)))) (q (q (ReplayFast.packedGroup 6 0x1104176824104ee0912120c2310dd60a5c49b856a8333003400087a501031a8407194408087219c632400d8002010c040800d04e627bc13987a50472308422084490432088c13980e9029e09cc03b8a610332314c7128d1f10ea0a5404581011b2d06660cc8d2b04ba37b46028c5d0c6a090212ec8630c6e37bc6038c5f048315740bd88750b220c8a006c0810f4a010c11c8001001a0ed414089ef076a3084174824516ea06665bf88631702053e9e787f7105e0662006c043001a08e4112813f05da111201cc0350105003604087a5008608e46108001046205140a58245017600e41408013001a17d465193b70d5a053c12e816d065213142c18519059609047bd92bd1ef10036006851906ad00e613380388333208c12685f72c81003697e85450b0249ac930902324da0034250819886e70ba41224081800209dc040800106db09d44f74081808608e4610800104d609d404086eb0dde4bf4220858706ae14642a282ed204649b4930824509ce2d7a1abd2fd0b0e0d5c5af8b5516ea1554811926d09ce49821abc2cb06173c7c08f800c8597046c814902717b63f7a122c2451e3e044479340818002010c0408275058f110461080e884730b8c54e4199823608e2040c27504d61a8437686d70dd6112411184410f5202040a89609058e005c6fc9567033102063d4857f184208c414f82e303325534ab395a71b1e0bb404082979b7216c45c14081861223b46588081048b045408d8f928393046c7be41998afe146497e8c21033209043c681c915f5090693d927d0dea09020e4c78d101a07246968dd11be238747148917181109067bf927d0ed246b20e4c5c1107e046c813406780ce30220ccc2310c8254fc4ba85c50b920bb40ae80752542545202fc1d11331010e021805f000209cc4f7405f80be010c00082730f4a3084224844103a607740f1822301d209cc12686ab00a6298406a81990fca19dc3fa87b711e2208c4fa93930b0e171429d84da833309cc1268053046217dca7188232c06113c2ed87fb012600c40ac841917d1021612693cf0fee20bc4d3405f808609dc00040438002010c02f808505021e946108225076a059e22280e9884e052a042c26713dd017e02180010d42036ca2040438086017c000407180e2042a02fc05305960bfc02982cb0162039414f805f1842002202fc05f076a004c02980b101ca092c07487a50596308404292fd0bea052c425814f03ba43e4898890921e1053ea9f80f326f5052ea608c0b274a38ca042cc2101d21e9402f83b5028a004c02980b101ca092c14f82cb010a077408486050bea4eda0a2cb7f16ea21b45be4109824244aa042c6411842169ca9f85c728022154a608db91816048404240f3a8021ff442a40e984ea017e02f8280815f07246c3405f9842014c16580b101ca0a7c0048441081211240f181dd0446086402f80ae810b0c6c2c3926d23a6021493040af8d42308411880af16fe2c545ba89e306c2218cb128b81019f1b6c22c40af9842048406786ef272a538c2c3924d218a469493791d324c2065c35c828f0e2a2fec5f981bb015e276a004cf531efa3d2c18488ed11d232c497a8008819f1a846108121019e192ca05954d0fc2500418d88551f0a150c92690c5067648b2067d51f15e646b493d927d23b649c437c8089985e160a02fc0530162039422084090892078c0ee822304320b2c14f86a104621ea437686d70c3e15fc38785190c9a14bc02f8c1a81033df47b78f4b01123d8a02fc6eb0d42308411894012a3e017c188878d11da46b493e95d11efd017e610805f01023d4c7bd8f75010b1be434883a281031bac37684ab126e0204604807f1ba10206040807f1baa219c6e34081972a0d845ff405f8dd6500461085c100be297c8d6927b24fa476c37c876880bf1bac36b86ed126e4ad402f8b5b00ce01fc6bb8c411b7a37140df87cf29f5019e4a88bfc80bf21b442f93451bd2115c934404b822a3cfa023d06320ba40dc8339055107e1a52021c00100a60b2c610823104d6099c3d280470072010c025805f02a2039401384d700ce15144e284c080cf4784006905f0b9e474a02fc81304d61e941338c21053e017c18488ed04be1124111839f0116121436883970922252202fcc2124da49bc343839c808f09ac3d28053008e039405880b70b2d011e13587a504ce014c1658c21053e00e4021804700973dbc82c924f0b9e472a023c813061223b41cf931b0b0d010e8ea8f7924e6173c830403985e61102001c2b924e5000612d8039000248249058f5d0dea1dec0018047240a010c8298ab308262eaa021c0470f522a8c14f804305ca0124904920b0ef61bd476c825b046a01a432192ad05da0ba40748c6d233a213c35c874d1c662674658825701e60db2023c29f0086137417280492412482c3bd91630d263b6412d8235027213f427985012406011c025805f052e0d5c138806d05ce481c9568c6d0d6603a44278e3318160e1202fd163008e112c904877b0d261bd41148ed71db6096c17482ed233a31b435c884f0e9a26744cd8a25196224ac967897b048a019c12b84610bd21c7c1b8837306ea178c3e384148097140427984fd0272012405a87a504e20d5c17683fc80870b94024825b2a8204dc8834003800200e47ae82e502a2000c55187a9240a038c904920b0ef6) (q (ReplayFast.packedGroup 6 0x93435582c783ba078c54f8b610f6e306a0e7c25b02b30bbc1da8440820b390c341881b0b1e42ba06fc5fb138a246c126881b04e64a5206ac0d50bf61d9c03e875b0ec2014c11886c5049627b472188e5103609cc3db80c90fb2557408284c32ad2174419492ad11f607a40ac405bab1a5102023c0010eca0004023823905ca0bbc178844102520a5c1398244808f011c00080e301ba054414b80df058e0bbc02d843b16d9016e02380e30002037414b80df039e1eb427e82c705de0be420c841f05ea038432187770892074c0ee81512882246c39386852b1a50b402d80b31cd23bec7898f1111023b9a163c0e101c6110422281dd04b3184400941cf8f4209d413b82c70881037e3b3807d0eb61d84071815101ae0374070864309ba096c770823505d60bbc14e82f11756110422281c70446077407587a109e613f42bb89411b561a1400186b701fa06dc06f80a3002601742c98259179e119207ed18705724992001c003231503ae00382b923120464826404780021d94075823100020d5c3d680470afa15d44f7822525fa01f41d9801304e6123430b8641102a303407e939d01f6533406d94b9260e246cac695810b59011e00080eb06ae1eb414b87670afe0c640238239048a0bbc049c2730881011e00080eb06ae1eb43b3857f0632124403e887508560a5c118877700a6551c1c08273243609a40498449163e4ab40f181dd0636011a05bcf0b054e3b0a023d54700a61f8402d8387053e50b4983872701ca073cac68047016e03b43178cfd1e2654ba1c3c30911da23a41cf8cb125ea0e1405586d12756209c40591a0815749cc05591d4870b41848289063209e1be434388e687030dd413382fb0876012a1bad4bd08810c663bb82f705f20bc42228d2f0472078c0e981dd0b1617d4a8f8319114e55343db829f0a663be47818ee71d6e013e1b8804e86e7218c6f943578f4209dc13a89ef08820a5c163c2f9014d07ce090811b2045049678382a70015042660a904c81e7042479f40eb800203ac3b2801304b60b9405a8235024a1eb407995a703e60bac13f80930966545418d41f3824a1eb412d82e50e12059c0ccc7670afd053e8269055068a40da079c2e50e12059c0a780f282cf02d409480db1bf1053e3d6876705d615fc259827e824b096c3d0827905e2029c567829681e7190417285ad03ba0bbc22240eb8002096c1778440814f2f347bb81191e4d012e02590448113452c826918b157e464202dcf011d6a398455f8f0e80772d9c141400d80a6038c0e980b28003022401d800d0002029c904920b0ef60ed48fa89ef08921104111821900b64f3c418882f01d6053a02dc643100a1374904920b0ef60b2c067883f241a016c90386870d661b2c4c3897b0d2e0a7ca4389c512364ef202dd209107e4834905877b0c861bbc13b826b1eba4674079812500b603ac3ec92f90a22038c48d405b8c863b6476e82310cf213443178c1b266a0744289805b0b0a1ffc97441258f6e0f8450840f3a4121dec8d982391212077443190a3032e2fea067ce2503423172053c03b001a0004904920b0ef6052c0678275014e481a067d2090ef603a2044c001001a00ec067808881d708c4377827727963d744f18ac513f5033e904920b01e6481c3598687100a1bd43bd83b50d9647d44f78449088226144c38223043210244b4897b024a03ac42593cf0e96033c28c807c824b09343558687100a2b745708bfb26de1ebc3f28d1f0bee0e5c41187fb011503ae3bd82cb0d661a1c37a8ed71db6059c42688631bda301462e87210aba361c31a85ed02f6031c902896f024a161c303895b01d6124422641679bde301c62f874b1162361a079d20b0ef60ed437789ef25fa161c901920509c2156c6f140cf905e20c4425880504624f2c90386b30709022601d800d00020224903920924161dec0a580a7a57a483435580f32a510226006803b0002482c13a827704d63d748ce92090ef602247fc80a7019737ac6f1886d1bd9029e27384e5240612c49024089a3ea022490289ef08920774111858d2145022690486f50ef627bc044403b8f4a1bac01d408180324aaa01dc7a90102137400087a5001a482490586f504ea09dc135844908823d748ce82230d7200ec7fc823905da414c05380ca807709ac8ce82771eba09d48fa856d00fa13743508ed91dba08c427e84f303ba480c60d90a30d2224dc0cb803b00ce2034906408180021e943d4800d2416482437a877b04ea1bb413b826b13de3d748ce8c2f0afd00ee01d844b045655348f4836b2856235c4948965137e119202cc05300b61452006c059076a0004006819900b23084040822502cd02063218c21019e08e4b1682730296051412280bb084e0202067c01300a6038c308814b03ba2172040c231254a216445b824b178101660cc800d00020b1c4f78441010208e4067814f058e27bc22484410446020411c80cf049a1aac321962d184208c41658357009a24e402c809311e24ba472181f3290d0166321851101460164a9e81f70b0a4fa2067c0cf18420b2c13b82ed04890d5e1b98280810330840718081048203a607484408647386470788631c350b2e5c08b7f10c62dd212ed2b50e1655ac53740cf8d42190cb168231019d090648d824c833300043d28275033208e43d4800d0ada01f42bd87a50002) (ReplayFast.packedGroup 6 0x228c0c54001806e000c90480470002018c06a80eb00b61fdc3a084270ede1dcc3b588570882111422e882f0756089410c86ad0d421aac1979203240e483440d91e90f1620fc2fd8695187230145bf8e0506de373202dc0370002000c02d80632412481c343878b240e201405e83b508820be404a405b800200dc0ac8001000600dc03180d5080a1af40758ed91dba0ed4377827723ea11042248f5d08320be40ee81d303c6414c85192b9032e0ca408b92050a5a161c60d80e300b5035601b800100061bac90492070d0e1ddc40280d504720bac178809481ab1d9c3d692070eee018c402920902120354302857f25fa414c086813924061c4c7ae40d581aa037a084c0e309fa054448d9203275e099c13981092339059e90284eb240503ae11183b70891034e478857100fa390a04ac11520a5018e402920904b60b948b1869305d60bbc178919d20a6018c04a80d302ce481c22084451032077490680eb2145059e3c5866081d720fc1ae8d2b1a45034e04a825b05d64674178905300c60bbc90491630d260b9405a8709100a011c06984870ede1dcc14e845d01c6160c90287910a8a19843719206812b096c175919d05e2414c031920922c61a4c40287770cc21bac90340378006000407581672412011c01b876f084e1dcc3b5845d0d421aac90392bd241900de0b38ed924123b740a5878b240e1af4350827504d609dc37891f5088211248ce8f5d09220bbc17c822300c246cc11c905303a6078c0ee92b9214602540cb8037165e0c944444167a412011c12d82e522c61c241778441088a078c0ee816702961dbc3b9845d0cd6428c2208013031e229c2e38662831f110443a8079065e0d148f441678f161e4490392050d7a187c009831b252e16b20b2c9911ff104a68fa919d06d647a2092d1f50882204c17a811582ca4672084c5071eb903ae0019209000203ac90387ad021202f48ce8115025227bcae1857b05de09cc97e92151eba480c2838150822b03ac08480bd233a482490386870f5a1ddc08a91b30472049407184fd02a2480c2838f5d04e647d4409844102ca0be482941258ece1ddc76c8edd0afe124403886df20a5045607581092412481c34387650eee045414b40bd84d2099c1ba407190ea10ac3b287670ec20be405e80b1021601c42228d2f183612243dd8802822b0bbc17582f108824674829827300c63d74330810f10163fe4a90920c8213481c43a875b0eee096c172916305de0bac1788167088211148ce827f20a601e41d981dd009216fc851849106ba0d14051920d08de47a2075c7650f424814075827504ee27bc2208f5d052e0be4079c11720a503ae3d092050eb61d9412d82e505de0bc40b3844120a60a5c13c81171eb902de1a290a28157217c6f340939b5a36c44368db2808f08c411a825a801b1f64195400783e60c2a001c0010006011c049800701ba0562003c09302b2024c0718075000e1e4c0e78f071e1613cc1da844108920bbc20c8c1b00b6096a003c0e302a2024c32182cb076a110422482ef05f2106412d80b7024a016c0068007054e474c08c9050812702ac06e82e5012608e2055c0ab0c861dcc3b7876b01d60b9411c823105de117435686ab0a221b1c69740eb81561dcc07180e1084e111422081dd02a2004c12c895504b6073c17880eb028902ae08480e301ba05440a58305052d011e0558075008d03a6112885c81a7096c1728709016a036c3a0829c80eb0ed459540478002000c055807504720b94023809393de089413982f1027d011e0008003015601d411c870905ca08c417782f10ee61dbc22e86a1008e024c08a4075831e011c12080e900a608c432789ef044a036c069827304ce004c2229485138a5104429953f064219b40eb95150b8a1724a79807481d30514074827300260e1421d80f328fe012a1c2c641088a0774a8f836d8d561f7ca0087fd10ad090612d82350e12109c17587730ede21d4220844508ba09fc0098079044a078c0ee866b0092255445394ff0bea1ef42a2922d23120d14862418f831e09d4595418f84b61c2411a86bd084e1dcc220844508ba004c0f181dd0d3a172a08ac1450b06029a055c003000202ac0ac8109821208e2055c001000604541da887513de112422081e303a6077411182ef05f20bd412d82310482011c1ba824d01161aac05581511af64de405b879911e102ae120804700a6201414f830911da23a41cf92f5031e124436880ab0709063e03b88050b0e4e9c05194e300ba0c8c16f855b090a25246f1818f1b850b7e93591a524c21a2c330424184ee1bbc2c380a70596073e3c9879b24d904560018001022a073c0a8814b060a011c1b68296839f096c084c2ef05e204a4084411581b6073c16f814b052e1e4c3cd804724da09dc3608f7b022a418a0e7c0db05de0bc4084c14b052e1e4c023844120c609e408a8f7a808f1e4c3cb92728007000402381cf0006056207ec5b90499000e37587ad100a1ddc07184fd00060ed4120400382a2096c00180fd05d60bc43458bab02ca04221c0c225027d0d5e89690f1232e41120e7c001039e011c0acc15904710ca65878b0d10c62c1a18cd26320ba465c8d141cf808e25640008047039e1e8418c857100fa08c44b383b511e2078c0e9824d0ba61aac3cc4319880a1e840e792fd0afe19342968967076a))) (q (ReplayFast.packedGroup 6 0x51c0a083e1087602ec4438c13010a01ac23880f709e9021618782b711da452c8c795d11e8901ae035919c80730e0c59194cd025a0c0a01ac00100121c0c11a8aa30e7e13740a88297006a221c95a81c70072396c12c84f500be01ac08f8b0080d7458c9058f5d240a25fc9014039800200d422287030e7e13e401c405f9ff207cc78f40358e062c8c6fc80bb02c9002600080db0d4e002401a808501b6000401a804d00121a9c11880eb00d60bfc0348273089209340988093020603f406a85d30fea1f9405c805f0e6a2bbc2958ae280bf1a9c39b921b0e021bfc02f94e08173002401a80db009a03ac00082ff00d209cc224813101aa1fd408180fd04622a8c39a80b881ab20dc47880a28173000406d86a701d6002401a8273049a01ac17f84410892082409889bd00d21cdcaa487010dfe1f9429a85f70216208c05c85d31331024e0e4825680d703ac06d8001006a013400486a704621ddc3d5827312ce4ebc4de813d02060a7c16c87330e56486c069857f0c9a01ac04993df25c2252c017892f01e60e748ce91f523d20cdc1b58a3e81274e4c06a853c80d7069c051802500d64d544a5809282070c5c01a40f3a0523f7c80b829320162d3c4c240eb81b609dc01ac0350862002201ac009006a0ed4140403580120ed44f783fd01b6000401a829f05b203ac20983bb0f1203ca075c0350002002437783fd01b60b6423a8587053e0ed4220844905960594104848b01d6033c23081a11b8601fc5fd403580120ed422084490dde0ff400080db0d4e08c40a88b6f0e7a1ce433c812108ea161427d851905fe21d408381030832073c2098305233a46cc9058f5d1ff2480c11586b92892018405480350896235c46f897d12da05243aa8031066a21a44308057066e348a0e7c4db0595048635387390dfe1c0439e850309620b2c01cc50303a6073c01c81211dfa3bfc3ea4475800e12c41654413895621a423a43fda9ce00221ddd19d2366482c7ae88d51ff1021613b827301090d9e90184e32409095e9058781240d07263c4879724e9063e030865c825f063c0a24009898a00240a540f3839240a201ccedd1db21f52004c4c50eee036c12b810d05fe00e43d5812f026615f42bd92fd07c203cc1dd8311001223b465883fd23564afc93a40f3a33a3d7490380f3051900e612b82ff0002036c1b3827700710a3e7d190210b2a40aa01cc7a3021a1ddc376828f0776054400483110e6623b497e8cb1111a2adc1fe91ab24ce00e424e926e87fb484455c43bb861e23b46588ab7054a2aea147c10d233a46cc9058f5d1ff202a4a24828f11ba0a7c4478039138a27621b3c12d04ea112212bc77701b6000426884d70f561384139844908820bfc104825706ce0a7c399921b07760e7618488ed11d20e7c97a839d2356494493a92671026104a1cec3fd0ac247441ce91ca87fb475437d9134877740a48109025202e0e76345839c86cf000406d8a8109c10c5e06d804d2a8a000212bc04d05fe088c9c984b304ad0a4e8149021204a0f1c61883fc84af1ddc8ce91b324163fe490391f5240608ac05486fb078e204c225868b012a1b2c9b7822300d226143d79393062e4bd42b882570526042c1b3836b0776009c19a91e889c3135c2688281052e138417e843b15e91386883843b05f9136e27084db054a046c7a944dba0523f7c7f384db1e3d13868ce91b324163d7426dc6fb0ed1135e00080db09a21e8c14b8277000f001c7ae8ff9023a48121f0cff907c23f7a268c001015a036a266c21900c9067e164869b02721eaa002d205234a49bc002878917b1036e0cf82e105fe04b417080db154a05420cfc19f098b109c17e4415a5a610520cfc2e1033e0ed413d827d009251bc37784c181d6028a0cfc19f029512ee21d8aa4896312c43c3879b241512c6902878924dd118e37583b504f9067e170800105fa118c399850302a2067c552843b04f60124a3784b488c7000417082ff01620bf43bb84b1053e118c17e843b04f609f4024946f0dda12d611180a288c71124883913121e2437487c8bd908c63cfc3468279225912c60728051009209ec16494e7002610ec39f95672b0d12ae5c3886f08e9127e2f68782892b3a8476c82a10015122e0048f5c89131a8c700448586f63eda23acb7b16ea21845bc446f81ae23349eb4463861223b44748a2525ea2e3a230cc5f10c6314a22bcf5d20a647d4901920710261c4a079d2030942481a053c0a701e63d72122c12f0f510596122816488ab109c0a5444d9a420e6c5db4415926e2152209c6b707fb1a2c36543e1a61e3c7ca249028879f044482243a387463d12079c0f3240902de8f480b722c5012e0259106845b1284116899e8747090c7ba438780d626821c2d32b275500e6030803886df17dc2fd92f88657186c9cc42599fbe3d2c08e91a4829709640a5430b980630144368bfa84b721e45ff88611801096612c94bf1c562184714425990ca21c44358e2c848334ac68f41cf9c7e38f460d41a9a9c21f920c7c18f10e221ac5bc418fac4a2dda08ac5650abd0426084811482b32d448264117a4ea2d44830411589463dd2084c49b093a3de206fc1a925fd035630c95ae817b1adc34686cb0b3248e2055c9990fc9024e2c585d880c7122c2bf405b852e024c2b18de901563792023cd5314f100de17581148007) (q (ReplayFast.packedGroup 6 0x4003829f000a1e743bb82d305b209f417d843b225a4114883838521e1001e0008007150200da034cff91fbe01ac812405ba0a6059c9034037800e054400080050f3e1e743bb86fd00d2523c72d8035046a0bc4031827d076a004c02d8097011a050c21d80370d4650044fb87b90e7e18fcb008f8c80b70004002879d04fa004c1d383b502a201a4a4782f10f3e1ddc37e805b0c7e0004397800502a2523c17880351cb61e7c3ce87770dfa1d8417780372b9a03249868f8c806f3304a478085155a02244058689006e414a02dc1510e7e1a9435180850d8e016a034c001000e05440668001000a1e7413e801307660ed437e8007012a142c27c85090e5e01240a880d701e601a49c985f50b4a2404a7695ad2a2903ce00080050f3e018c3ce827d002603cc11a83830ec2533495a81c703ba27d4a6d40f3800200143ce827d09760bea066c137088a2c8c55240958e7e19b433786a50d4609f41d980130c82265c363816d26f202341b2400782a20004002879f0f3a1ddc37e80950d4e02b4003873f09ba539c14082970026323c98389c50b260bc401980cd13b2036c08491d3054a408a06dd1d5054a4092066c0b7061e23b4658892b08be3dd48d192bf24c502de8ce8ff9240e0a347ae4095800200143ce827e810b0214660406388a2114c29b4009816e3e4a002c001001200140318431084e2cac42d88590b8e186c00994ed2bee036a031c0630012000438180052a720254166823502ba033413e83b508aa0c0a066c69b084e22da031c00900021c0c0029539012a1cc403180f301b601f4213945d0b8e53b469740638002002438180052a72025439882cd070608d40ae92d310aa186c316806301ea1eac13f813d03e90256213888680c7000400482350e0600140ae80f504fe1eac04a87310e664b4c42a80631359025611a870302ba03d40a880cd016a02fc66080f70d4602544058aac81ef03d413f87ab0e7e15dc04085e5126503d634d841481e70bb46fb40db846a0bb445b40cd963655ea027d05302264812002c0010012013c3868004817b388c60186350aba4d4a002c04f000a09f41da814a812b330404986850d462ab407a809501130adc04440b79ff20464811408581ea2ab2027c0010012001402780850f5615ec38182cd0d4e1cfa042c0050f560024000804f059a1a9c381873f0ada140c27f82cd0d4e25e44d58015002e55ec05b8085021502de18183df03ed013e002800100121c0c11a804f0e5e1ccc0a887ab174615ec2bb856d0a0613c427f807d1cb609fc13e83b500260ecc0408df92af60c0c0e3806912824dfca0485ac810b072c0fb4081803e3232027c777000a00043d5827f019a0a7c027810d0afa04f409983af06ae46748b1920b20a60e84901404f800a09f41da8001019a1cc400482d3053e001413e827f0eee004c1d98079074e036c21d8085010202dc14f8295009e2c84196815727f902de38194090192013e18488ed144a02dc383914b230a013c8b840b7a4ea469c92d922f078e0dc40dd4081860601a414f919d22c6482c9039249017a1244405829526fe028c9068081016d02161818069053e3fe48148fdf010a407c1e381bb09220dc414a80a32016006459040db852e002422280db05da0f3c88340db85da036a066c00504fa09fc3d5800100121c0c39f866b0d4603cc0cf809b027a01e41d380cc81eb3f7c55f8f9281e70014004827f00be0004381873f0d4619b4335827d046a004c1d98079074e033421d8887038e0c0c05d806926c903362228df9002e009c05f833113aa0cfa042cfdf1f9e2e7481240638d8612bc031406b95923e4a002c00100120014035870d000209dc16687030f4602b401c86eb052e323c05d8df904ea1102035c00900020014166869b00d50016000869b00121c0c11a8005010a03cc07b82791272057407d814b0dde1b6c9e580cd13de002449c815d00021c0c11a814b1c86112414f80f509e2161427f853d0b8a207c12e87b9260607440818413020e03fc6958d23023b218469241079ff21e24814410381b60b2c12080ff866e04440a740f5801224e42588539052a0b2c220844908120a1407a80cf08c2556420f81b90116247c6cb40fb80020024042869b2add03de0008009010a225a079cb2304f21102042c005001200043bb87a3010a0a7c16987331a6e1bac13c86ed1272036c02d810d007e0c344768a25196203cc121914b231e4f5482640f3a3460a44933403fa2c60d9c8299203007e090c5fa8b2680b70a5c02d80eb823e044482f405b86ce016c90240db9ff240a47ef8dfb1f250216002800904f21bb44f7808481733f7c80b836b201502160008703088237e400b801f096a1122035c7030e7d017e05a92e4800b00141da827a806b3a8476c82b71cb100160a580010d3600243bb87a30dae1bb413d80cd00260ecc03c83a7006a0b4c3998039052e051c21d821f028200e41f0829f0b26579407f80fb000a123c02f830f11da2894658892b00d611dc4db80191642064c19f95830b3e177475b8f0d289238fa035c3a30cce01ac271849d08bd01ae8d1944924cd017e8ce916324163d74900944900c2213c46b881d1196196491c403980be00e490281f31eed00e608e811f1eb900d6004823500021c0c551827b00261ddc0a8873f09ba00d408680391cb6) (ReplayFast.packedGroup 6 0x1c7431e884881531d942138579014f1d942b584271149027e4388da0812f04045ea40958c7a08542744093917e0a144878074811b33ec2f78d10811310cc0a6406993524b1403440858e2e1c746234075905a0f2a039d1fd15963fda038c189075a06c2037c9f30b1101a62a9865a8097564c5de8399179101266e0911f06ba4362003cf3d086a3ed2002c8a103dd0006024800504c6097c00382f305ee08cc000844104de099c1da80130b16012c0a5864f10b621642e385db0bae186c314862d29da57dc95b404b800e001417482e101620bcc22282f700021eac281806901ca01440f18ca32a96012a034c001000e001417482e105ee1eac05882f3088a01cc398804b0ae210ac085404b8a0650742bf8b590a5e074c0ee82c727f90126002800705e60ba4220844504ce0d2a01cc1c707d9002649488ea800f001413182610072002400382330002012c134826d0882112417a82e7084e10640ae82e1029601243d5850300d20544752849503c64ab499980b32b1a1cfa034c2e10a06057414f873114ea1ebc03484b3244101a604980688097001413080390012001c119800100de01c414b80a702ca012c3cf850302ba01d4141801308760c0438182d3016a1cfca8a81e32a9501d6056816480e31d942b5842702ba216c45b861b1a5e171c1fd406f8072001c000812f0296029c0b284270a06119c2c1406980d20c24905920722c647d490191b30d6608a4346881308961bec9b7406b8912390c472403fa7be239401d40398012001401c826d000212241348261000e08cc224844105ea0b9c0ae82e1009203542e685d31c861c0437f8c1a807300141318009046600041da837508820a0c1738071015a024c1da828302ca00e40a889c500dd00e60b287ab01260ed41418489100a0a7c39587330492034ca0a8457007e0c1c47688e9073e4bd4035803880e3001411980010912057422c800700c6029c0b285032ac10026002827104de001c000844105ce109c00487a30dd6029c14b4009800a09ac170814b000a09c400380010dde018c05385030b0d001e0038009000a27bc13787ab142e08cc009807102760984246407193de0014136838080df115c06d830f11da0e7c01f806b1862204c1b1406b8d161b4436584a10d663df201fc03f204101a647688e9144a4bd4034824324ce41745a891d080d3463c0ac9154807f499c90891d08073045c8ea40098002001c3cf8005001209b4567403781ba1cfa004c0090009001e074800680130bd42204007880a052a002c007000a1d940008005000e109c3b9876f01121bf4220844500d201ac01c807510ea004c04580370c7e03a40a2800901c60774aa5873880130b841788008806f09fc03b803907660c2c03c83950dfa1cf439b956501960a7c3528037028a02f49b988b512e6361c6fe8e250a8e501a01bc039021a00dc09b803e80d7109c3b9807d0dfa1a6c3738915029a038cabc4069800e109c2228441000200143b9876f0dfa01a403580710a0613fc278813d00de161425c808481131bf411886a708b9021603e8427002657dc7c095ad029901c60008005000e109c3b9806900fa0b24292814c80df111403e864f0fee089442b85850c5a17ec40d8fed020a55e49b5406b800a001c21384450ee608942c140698ee601f437e869b0dce24540a685032af100de178812b05c1001e0038405006d01760aa8b20800f00dc0038001000a1bf41da88750912110422482f9084a0bbc20c805d05c201a4140824d00ee1cdc031956b001203f45f48a9f09fe13ec3ba930303a2085c5b087f525fe01ac12d806f00e206840bd8ce11aca179c6ac40719866218461a406f817204a4088879720c101ae1918241019e022c230891102022f4a034c27702ca018e20982ca80bb000401b83b500ba000401b806300d2140c3f440698002001437e80070d7a1dd401b80630dde01241da844100d213e4a3a806f098101a6244873680c70ed4056827a80bb02b413e405b960e21a4587403f807e01a2027d4d71f1900e601c879b0f2a481a01cd2050f2e49aa01bc14b000f001400087770f3a1e7c003829f0e6600dc40283b529ce09f416c82cd00720434044959100d20ebc0278311063223b447488eb073e224c035906120be126c368403980021e741da84410f3e0be400083b504fa0b64a73804d125a201414f877700c600244a5878f00d203541b7805d05be016c188831911d60104271889301a100de00080070e620a7c002879f0f3a1bf401b80710072043404282cd01120e9c1398147087602343bb831111da32c41cf8761012a025c04f9199234a3d2c05491f709462d7204fd2bf0d6e3dcc0dd823f06e23dfc0648f62812f47548d38f790152063c8fb40959fbe409495f8f1e811b481c9028f5d094602da044c44902620a0201cc001000a001c01b80710f3e0a5c01c808504e60be42204085806e0004002800700e20bc416e40718e661e7416c827f04fa0124095934d0766004c9c9858b00e100de00080070e660a7c002879f0f3a1ddc01b8009052e01a40a0809f075e00fc1668273009e0c4418c88ed11d223ac1cf889300d64184827905f0d6e1a2c24d86cc80d7010459384e323a60c948d2404fa0a6481c901868b024900fe01f8311063223b451282432296462c564904c80130024075804e806f))))) (q (q (q (ReplayFast.packedGroup 6 0x293c5298d0119d606fc9dd85b5117e230468586d3116a1d9c0998cf50c7228bc68a815b0c8217dc1fd94e10dd648820a7c397020205745458a890bee003451481a68263101c0978067028e1104071873305c60bbc098410f8762316207dc0fb080e067207dc0b90326101c097844904462e44203812f0892088c0a081628173101c0ce810f01f602e40c98067162e04bc203813b0882102463287f11852050461e882d041a24144818953139e361c4288c490e8604c637581c2821f101c0ce80fb0172101c09794b5172903ee431810f01f602e40c98067080e04bc098813584321122098cc2b187e24441fa8c51026a17dc51a410f90c6043a048c09111b1043e05c8193080e04bc224822304322e5a07dc863021e05f40e386370172064c033812f0262056458c8a1d143e30ac1cb891109023144621864111ca1ba4235894b01f504c605c8193025e04c2087c8630172064c08741318f4e04c2087c407025e11240ac8223172d02e605c810f0bda064c0338407025e05040a78441089210240d0816502da06e40cf8783275202bc683419f8bee28a454a8a97033d06e62f6817f037206fc3c18d1b10fe341a0dcccf11b260e5c276947a82db21a42f68d2b0f0636820b2cda9039237d20a7cb3b170e1e0c5a540b9821e064c0338407025e05040b2800110c6210c4208441089202e420481a102da053c2fb8a2903720fd45788a6b033f067c9d741b98bee28a40068a9902562a6c1cb81a794ea49640cfc6eb037505b60bf891119e634240df887e82cb218c0b683971679043e087814103f6064c0338407025e059422084490446072c5868a071bae06844b78be711ee06e437585df10450596203812f296a1d22087c1410326101c097810f0891051e0a08193080e051a0a7cd95020234720a3c0b9000103ee07d87a4821f088c0b14067880e06740c9814f0282019c6b18e2918aa067c0b240678326053c0e78407052e051c0878066812f30245e38bbb012e2e4a0a7c407029e067610c8146829f073c203812f0326053c44180011b7605242208409033a23040d38dbe833b05f41cd88b5120606741bc834102cd069ea56814102c9053e0c98407025e069c224410f8432033402181a1029e361c4b78dd702824eec08741a786c2010a0b3c1671a45064e20381a682bb0fd40c9815c83a3049447041cf8446101c0a341cb97ae2e549dd8bc8830f11fc411408f811e061a0ddc00d0fb6279a0dcc7f50dd624b44a58ac30f4a092c17a827c836b2d045898b4902022cd20acc12f083606d20a0c12f0281036e06d8158834f04bc595419f8202348208ec11d1a3d055e04588611acd051e224812f880e10ac1da8147025e055c1d38079076606e40cf9499034e38a20cfd499033e302471a849f1add055e0978157002606ec50d80a8837701e41d38147037638a40d38d9a8377004c0ab81bb06c22be405441c9a896361a097c3a7080e051c03c81c9025e063e0c78c36825f063c09741c9839201e420381470396063c0b241cb831e043a0e4c0790026055c2038147037607246a080a88393063c1b08a93015106ee203885c8373010c62b4189821e05920b1c163294e218c35a416d83122dec59a8b4902da2d020c4c1b910c6062400041b990c62d320d3c8f91ac9067e08988f9019902460b88ca30121055e1da81568173067c05c83f5048102e605c8d96833f21844378d2507ea36720aec15d02f630b20c9cceb122236320abc1570432101c45c814a82af0e9c0ab418987ea2cf20b1cbb7031e2f420abc407028e0ecc0ab81632a6e056c0c48c6f00f20e540c9818f18c2270c714419380f230240c78bd482c7055c637815718b6051c1d9815702c651f40098395032638a46d28b8313864eec0ad88c11bae22d44b78d8b1b0e2ac20c9c14702ae062408080788313027c6cc416382c630220abc1570326343c0c9814700f223e40c4419397e2051c03c88f9013d024604892ac82bf0cb40af8b20831f0fd4000418d9b3206266898d9a82db1fc43004167937634820b2d49b1b3104260848bfa82bb33847af8d5882b3055c6b141498292358a0abc0db193d053e1b98df0828f0ed400983a70832051c0a58641038e100414a824f24621d4c25283e7106a4dec00c85f52b6e0e3c2d641499ace217c6b241478c821074a18938d288e05b408b41459a0a04046a44143a1b20cec86d4141883206d209ecd11130233ea099c571026504ee0988c6510d2317209bcd2b0e820492099c8e50dd2084a098c86f10c6317a097c86d1875010e631886d008504b61a9906a813f04b4436809e825b129c6d240db811621bc06d412b99e2218c67941298a962cf2087d49b021e3692066c0cd10da03344318d70800b1094002412589320e92090c4831675045e2e387fd114d03360668d72822b162c304411397de2962087c8631b4d04263bb825a820f134c5b44105821e195a07ec6db01f903de15f80f68207043408a400d8fea003207fc3ab144d03ee2e9879881ef27a43ae40f5883e0632079c427298903ae3cb8abe81d3523450c40db90e235ba06ace4104be273417d40d1808a44e2067c40f105a375c48688e3040201d42d78850819b219c6b740cb942218ba064c29f064e55ec29140bd856e3e6a05cc86f10c6368a05bc1e10fc502ce205891e811302243af807c8163) (q (ReplayFast.packedGroup 6 0xae47fa4193a0660ae4803417d8eda1f340f389c914fe251480e83471f9903ee8ba9195067a45fa072cae523cd028e56c86f6808f4b7405a81db03da281201bc3b52c5500b615382b31ffd00a60748d7f22d9008e11a82312af20b5200dc01b149e298c118823300f209f401186eb10de00ba011c01b0a36298a00dc06702a219fc11a8231046619bc11b8023008e00b455786f70052006c1b88347076a1f7ca46919e805b00dc33f866f005a0ed400987df032607b40f38996805b00b40114047804600dc21b802c803708c4119827d00ce054433f867b046a006c33782370fc61bdc037873906720dac19e86eb0fbe4532016c231046609f401b806702a219ec11a801b0cde08dc201802d0fc61bdc0378739062a0e643758a90805b00dc2018231046609f403381510cfe08d400d866f046e07b40f3876d01f62d8437586ef1e9213f428480dd0416297418a80e4805308d41188233046e2abc37b8371228e45141528fc4804700dc0ce843700ce054433f82350462006c3378237008e008c3ef80fb0f9a079c37b8ad700dd008e00e8233046e55c4118827d127600dc03381510cfe19ec11a802d003600a4337802319021bac37786dd0fca1ce405186410fc603740f38264808f08c401b819d086e08cc13e8a71008e1bac0be419d846208cc0ce819f14e2118c023419f874e42020c9c03700ce054411a8231046e29740c987e2833b00dc03381510cfe19ec11a82310cde08dc39c8a5d0fc605f484083ab0fbe064e5688349031f079c455417d94e2022c4378a7c806f019c0a8803700020fe41f98289152903964ee8a890ace2a3201bc037005e03942138a6910d2293a072c289148200dc03381510cf608d4118866f046e03940be83bf078645c41568739078105f61448a41006e00bc03381510cf619bc53187390e2e548a072c289148205f401bc06702a219ec11a82310cde0394a478037131903964eb806702a208d4118801b0052523c4c680e50a0623fc52785510ac629244048a4282fb00bc531806702a219ec11a866f299d04ce4348d3081c734ac08e8d22805f347c00e8a55005e34ac1108124805f00bc03ec22500f2166c695402f805e309410c8a551a56049498092bb0fee20bc418801d00f2182a017c02f166e04dc676808b2776375c4b78d291a56049431b87f7124a23c467b402f97722cdc6958b890e861dcc2568d0c805700bc531802a805f348c59d802f29fa17e467c81710d5201f4696937b2802219c3da943b1a6101f600e8b3b005e05c46918a6304460edc11093eb1a6221a469486eb25fd00be00e84df1852348c2018cf1037e298c1118d1b099217840178d2d076e17fc1108d31081e13dc6958d11043604cc6738cfb02fe1f5a017cd2304462fbc1d9859a80570074111887d013605ac0b781e72c2d00961f98000803b038c0c78af9031e19e433e86810cea19b47948aef00fa007422986790cfa00bc3408451005619b4012817c831f01f400e84530cf219f4017868108a200ac3368025031e21b44358ae302fb26c4033817c831f038c33c867d0d0219d433685a900ce038c03e801d08a619e433e802f0d021144015866d004a2b9c4318afd02fb5864a3387571af61cfca9c94b7033d038e0be80e30326007433c802b0cda019c0a882250e7606742228df9031d06760ce86750d0219f433686791e52064c0be80e300ce1cec0a8844f003a00bc20181ed03ce1c94983833314ae2d844558a5d06922b420cec19302fa038c33c866d00ce1cec00e802f005600940cf84bd296d064e228807d12ee05f6033801d005e00ac3368025032605f4072819f296e100c983819c833f019c0a8801d0cda4c1c3f1414182822db20bec89f0326190cb16806702a201f4326801d005e00ac3368025296e05f430681db031d064e03386790cda1cfc0c98738833b2bb40a8419380fa15b43b38aa2831f4c1c4c6417d8eb201f20b6c045225e43e43fc910682cb088c1de41639aea01920aec05312361844a9f415984320704412807d11f9055e0098572823f047c08881192031047e82d811f1f2104b60969072829f0a8c7cd85951fd5051e15d82af211e16548db40d580ce03520a0c1850546299a09ac34721b504c609882b505864442098d0d7057a439a097c35122d9043e4e28a2c82070dec594848480cf019c097921281f708c4ad6876c81c7113c2b7807c815f02bc2ad8b530aae2dd2057c9af015d02e620b8038815f040c6e185591bc5019e2038067025e2e82033c407025e04d405c8193080e04bc0338d65168a30cc0578d4b0882112420482231792361c4b78dd7295a050469c40af880e04bc0d0844880cf02e40c98067080e04bc0578d6714e230b45398b411052073c5e1817b01f611040a084091a6606fca5688bf1182243c45a80e31a8a18f42da8d4f026634f403f85f1173e3382071c1411a6604bc20384410812038c39982e319c20a141fa83ca81f702e4057819302ad02be43180b90326101c0978c35168e073c5e584410892050420481a11a76353405794ac8173101c0ce80b901f6348c05c819301f638b462b84110fe2101c0e78bff021e10646cd88212959043e097844081f7101c09781350172101c0a080fb031e308a07dc193017203ec03381470282043c4148407025e06d4098817d0002210c4208845029e) (ReplayFast.packedGroup 6 0x63e005862f141a4b0c52340a3831e052c0338b6f13ee074405187030e72100c49384270eda077c22340a38806063c0338b6f13ee07440a8845503961db40f380a28397007400d814b029a1a6c0c7943f0f79063e00e814b00ce19c400d86a70e7226b437e842710b1063600e8677003658bca8a81a882cf019c0a8948f08720c9a09bc57b0f5503c608981668117394474882b71d75021683e82a51f31016e00e86710e7219ec37e8458808b02fc4994003800601141d38a2a808b016c03381510006011409b839500ce054402d818f0806072c078808b00060634145801307660214a9f960d165d04de09b806702a2016c20181cb031e0c540c687270116000cabb83f1088e10241158285078a109448988ad010908ae00e801b00ce05440e1944103ce19a433586a1148e1e1415391f3257a47ba0e1c9e1027e0a9c15987d0810b02140e1420396864412045c01d000606340339487290a005c00d8019101e054402d808b165d0426084813f067603dc847413f94963f8a084ca33054e0acc19d8ff48117019c02d800302a201140018067031a016c48d9485009a100c09b8109072a111c1cb815105da107c0e6813f01161c6459f410980ce5214026891b02a201141018447000e0bb4213813f00c5016e201801d000606340338109290e521400b801b0032203c026891b026e55dc511822b2ac6019c0a88447037a0bb421381cd027e016c584422b80ce246c0a887b10407019c1da9485002e559c14e4109831a000c1018109088e0696a9f80128213100c1018003026e019c0c69577086e04ec3938423029629840d295630211080e201818d000604dcabb8202812f025c4f04203803a019c51889ab0cd6006c9428785013e080c2cd814a84070e9c06d8315223906f64f0802d067605520d4c6770352559a09dc1bd027648a41a49258827706f41aa833b2495025e016833d243e40cc15291e4805b47c480982a5238d000e21c818d00ce0544016814b0406000c0c7840301fd000e01682230212019c10180f1031a025ca43814b026e27140a8839708060864a7081cb0276000c4e14203805a080c11181088407080c0c68067012e521c48d802d029610f421c8137138a55dc0a8816108060894a7080ff0e4e018c0c580c72036086e19d90128407019c0c68097087a521c48d802d02962984abb8f3521523ea408d8202812f019c21e818d005a052c21c824d04d60e4404b84030e4d0556519909a812f019c0c6802d029610f412686a1260e055498e8a612c664f24084843904d60e44a2081372aee054404b81bd02c22b4c0c580c70407089403141bda1a642cc19e90be812f019c0a8818f00060e5c04b41558bee16aa04bc3cd057e4282016c439031a07940dc836d031a055409b8439087a100c0f281b9037a088c10c9577012e00b45c44155880610f4033872725921f9c0aa95d4805b063409b8439087a100c0ef81e5037206f41118219044a078403389c52aee054404b8389260a55b413482eb0986278452380af0b0e00b4519833b2485025e04f80db062a24fc04b8397244e48ac95e9228837b007400d86a1029906e600e84390036019c9848df70e0a20bc0c08784826f0634abb8067005e06f403c80e3026e06e40e88a610b3610e40ef8223241e03fc8fe8f6121521ef40cb820323e106e62cd806702a20c14112821a831b06340dc80e3045607842cd422b831a019c0a880e3037200bcabb82331a0255fc1158b34846755dc0338151031a038c0dc802f10de341cabf8b3b045708942cd4229a326226415b920e843f2b6c8f882b72025086e448886f166904de07181370e8223820dcc18d00f1063e04587190e2e352a084d5f102110636201818f03c2019c0a8818d2aee277a0c6c18f031a06acabb806702a20784a588046831f019c0c6818f1216107c0dc957700ce242c49392dd02a2086c95587b925022fac01387df042a19045e083ab06a206ec45d421b80ce05440c9835d041a0856a529506837752bc72b419383260b1490f82b7032506e6abb818d031e06e4033890b075606ea105c6150c4207c20ddc0670036242c493808925ba0544223899503be0754263835514ca1ee43f28a11037626620fdca0d0377282c72641b980ce006c0c7818d1216249c044814a831f55dc12a418daaee019c0a881b9031e1f8a04fc09f0319063e0dc957700ce05440dd818e8007019c0a88b2f02c2000a0c7c1b92aee019c0a88a5d119e0cec0c741cbaa26360438b8d82837710f44ef41b9837207ec0e58067087a06ea0e5c1cb03f7019c0a8957703f6082a109cea71d5218ba105c0672aee054410581e7041b077c291420b80ce05445018209041641d415f820d06763a6c0238fcc841b3a5c0238fca8417019c0a890891cc60afc023950684133a7474c833b1cc907be033815115b607bc26341fb83f6079c104820b058a2c947fb420ba3e20ce48fe4209856e284a0fdca15140507ce31789f51332173454f83690fc107be19d84ee83774b74abb815103b607b439286690e162a7c53641b980ce55dc0a8817d037206ec0e541cf9d26272c72541cbaaee019c0a881c9887a148a0e1cc5d0e3231220ddc1e715d22bac02341b980ce0544abb817d034e067c0f381ed0e4a19a438d81b58b5a004a0d3c2b7058a487c1a391f0833f064c58e8347033b))) (q (ReplayFast.packedGroup 6 0x218c079843903c2089421e8223030a066c59e8bbf034217b40bd8d0915ee1bac9d7871d205a0cb457f4185844a078403e806702ae066c59e81a11a121c7443d40f380ea218c095882b0c6e019c079818500ce444473c8e7b107e011c88a85230d560c8c18488af002e04660d4829c81e703cc2048079088d03ce03e80d1050a04ac0ab81bf0c8a0fc41e5891312a6145c0ff82010b6616dc32a89630a7e046428e87a9150a2cf43b18b3281a3019c4ef87b106e201e49d7407580fa019c0ab812b01e6066c698840f00ea0e7c142843d086e03421cfc067081e01d414282a5054e00ac5de839f08720784816439f93be1ec453d836d03ce557a03ac40f105a06fc1f880750166244c673851727521f045de40f380fa019c0958157037e0fc40cd8d31081e03cc094820f044a2ef40c28093812652b2079c0671a62103c0df83f100562ef42f694ad117e375c487896f00ea23dc1428d070342061203ec06702ae04ac017807d01c621bc3fb8b3b1116159c1cf80f31a364d6c4b785bb0eb23442079c01b0bee03ca1cfc43d086e0eac884840b19cd0e76180851482af0e6c10c801b02b2055a095ccf110de04ac0cd802e816f02dc4ef439b984630a4437886310da00bc615819b184d0e66384829c8723019c05f8448856728ec90f82b3200d0e3e8fc91fb045a3d6a1c4d5f705b108ae0e0822b12650a7e14f8a8e808f0a7c0234385853e27920aec29f1151016e14f805a82a30a7c0ae410f853e043a033c06702a101be14f806e809f0a7c027405f853e017a083c29f020d0e0614f8b6e86f70a7c3674295853e0a521bcc29f141d0dd614f892686e70a7cb194371853e246a1b7c29f146103fe14f80fe86db0a7c530436b853e242a1b4c29f0fb90d9e14f8f8c848f0a7c1234365853e55ea1b1c29f098d060614f818086b70a7c1ad435f853e4ed203dc29f00f50d5e14f92ec86970a7c1ff4345853e510219bc29f1bf10cb614f8e02864b0a7c5e040d9853e0362191c29f29090c6614f936a862f0a7caa24311853e563a186c29f2a810c2e14f951086130a7ca434307853e26aa180c29f25b90bfe14f92ca85f70a7c51142f9853e4ca2178c29f0e4d0bb614f928485c70a7c98342cf859e054216fc29f07d10b7614f873c85b30a7c39f429d853e0a72080ce250806365c01782d917f6137c08042d98806365c0178e2515be271c707815902010b56213814c8203040462942ad87e60fe46d040e181c20ab20a7c00b029e0a8c1508ea0829f3b641548e92817f09cc13a83b5002601e414f800107e60fe416a814f017e0b72147c2d30682423c1578f9c817f0a7c11894872b1e015c9428d9b0c820a3ca888a8f017e056416c81f4851f0a3ca4a880b0562487a0a7c29f00020fe41f989c505760a8c15e8641021e17d46bc82dd290e563c94282df151e053c8ef84a11ead0b7e819880b20610b766cd815d099a019416cc36118790b56000807907e60fe46d242d385a63fd41518fe285a70aec15791ae859b0b4c16682bb05463c62169c2d505760abc16942d5957a0a8c7f281971f350b4e8d88197211d0b3678d82af1e9d0b2e1828abc851f053c1659216829f0a8c15e91e2828f0d340a38957051e0a9484a859523a1051e0a3814f11650b2e15891ba8593019c0a883271c92391c7c642c580ce109421741e983d2560210fcbb107ee2ef2098c131225e437415c9106833b0d1410f82c50339069e43b8dba833f069c0cf426f85d609bc3d242c780ce054410a84c681230fdc000401d803a0242002c01d000902a600e80a8814f0074053406b803a01aa156c01d08dd0a5600e8c12852700747214291803a1e12146c01d101d0a2600e8530829b00740a64279803a2002138c01d0f9109b600e87ca84d700741af4221803a0882079c01d01e509a600e86d884cb00749514263803a2582130c01d26bd097600e93ca81f3007407c425b803a233212cc01d2559095e00e86828063007401840c580ce271400d822505ae03140078b6f02cf059c009420f8766083a113d4b32665083e43e801b02de007411393d102d6026cb0b822727a2079c107419380ce25320a4c19314c903360668148849f000407883f30311087633b866b00ce1cfa096c12d043a0d44541421da24a0d7486d4143849e08740a1424fa0e241cc19c906a825b04b483d424b8d462faa124c2491d363bd41a38ee2849309244fc8eae84930ce41a98eec848726cc5ab962e817b02f484740f581ea3932120c40319d63494207840d18463e2c67040e5948e039411f4233846640741a3900884670ce41a990148457035c070801d27424a2a0b3c63f042e27dc2d6400f8806003a07ac2a51d29028e4d18e44801f028c0338b6f001e58bc24487390e06059c1158be90ff603d20b3c5f700ce000c31f810f03ce077c0b384468457019c051848900b62dbc007962f0bee000c31f810f0e721c0c0718151035214240c7c6f71406162419c833b0109003e03380a309121ce438187010dfe1bf402d80e30006054412681cb031e100c007822b0eda02b41198439047e23d4072c3550692039211fca5b079908ce13582fc8457028c0e5806709121ce438086ff0006190c50681d913ea173440f400f8c8606ac007418f8146072c03384890e721c0c38086ff00b6038c5b780030c86063a0e5c5c30a9d) (q (ReplayFast.packedGroup 6 0x3db41758f50810f0cec26e8777032e021c8f7822d23d9021e3bb84dd02ae0a9408d814505d2021c91e924120ae12740824087845a021c251923a82af4044116900e828b471411691c2827b0c8c0268007072a029c18488af023e04ac37582810c3206040ae84f109ba1ddc40283710f560bac0938135027208b484b82a51f4904e679582a51e2904d684c82a51f4d049e8538f2d045a429208fc6190d560c2445780930106001c1ca83710056046606781bc814f020c0038395115e0dc40158309046255343f0811f019e06f409580a719f2046208fc8af06121f84a6d954d000e0e5412f957082330464015410984363ea2041c0cf0e22001c1b8802b06121aac08483090f7222bc0414119824e069a041d64129c254a2030d2bf11be25ac46e888f0d6e018434584a1036e1b34abf808280bb171c1c9400780ba10f4184800706e21abc009405d86e201744f080cf8646005c45783090d56100c08c40c5844606b202ec8af061204ac02e8135012b22bc1918017002a1aac09c405d861222bc09589b3000e0c8c00b801506e21aac118805d03ca060404987b702ba4c0c06787e1021e170c04a813d06ca10f421c856b02b2031408f413d887a304208fc10b052e062408f8ad4819f26cc003805d03ca06043db815d064622bc026830902560dc43da86eb115e538c40284dd0eee00ac21e94e70372208c1c785c3012a1eac17b8c8f023e0ca45b58161019e42ea02ec8af0646005c00a86ab02720172095c12b05ba0e0410b962e8273190c0c682d880bb0dc4003830903e1001e191804d0032005c457837106121874315862d00ba191c0c087b502ba0e0426e850f0eee56543d1879f0af607544578231000e111c13382fc826f073414b413583021ed41bd93df0fc1001e01584370872001c14683291b720a5c1c794e316d605847d082a52125017602e837103aa559c16f87b080bb0ed4313837113c20f640ea805c8257559c18c412986ca01ac0404127872e033208ec3db06490406080865f072a1db40ef90d882030e54080411382260d4c19c8eee82273ac419e8e9881a308cc06840ff86b21db40ef810101fe04041ac876d03be43aa080c3590eda077c1a98339223d03fe19e90d881e73bdc1a38e9c81df0d643b681df016103b64978649129d039e250808681a71efc41c40d19f960cf47ed40498092534483d40cfa1723e8485e84eb206902ce0d582488163449409a9116812b13fc4da40938f722d8203ec5c30baa06ba03bcee906723bc203ac12d005501b6912917f068e495a034c3d306d5017653d8e7f2246011c101405b8dee00a41a4834720fd012e015915f0dee0d740f3909e807b077c0d9402b82ae100c025802b1a46016c120811d1a4a00f403c802b00ba338467587f1037e00ac0338d2310560fc437593af137a1f0c4bb8d0b00d20f2418e831f00da2f8445f88c7118a274c05888511a021d0c09b406d844a00ac0338d2314a229341f880e717be1fbc6808cf50c7a1c7405884cb0a82270404a80ef0c6101a6015820f176e05ec11280671a460fc4489890d0a2e270410280b101ce2f7c680403d80562cd402d8d2500ce348c08e824119d606fc415804b00360fc402e8ce102fe1fc40348437087201b45db93bb0166231c14289d3007a034442887290e8601ac67a85f10926342c37589d080db10e402e802b19d601b40f393ec80db10e421b802b19c2348c41583f1016601b40338285064d01b6033836d0d7501a6015805b1a4a012c12080671a46047402e8ce10fe205fc67581bf10560fc49dd80b3019e230446382851382240c4e988510e860bf41288ac7072a111c0ef81e10dd64ebc55787a50f8622bc388884929c218ec68a405d805633ac0df806707e2107c60c80ff0f8207845578093176d016e015804b0036016c0b2872d04f2108caa98bb7166a56cc67a8773005e049c685405b805633ac0df8067003633840bf840b03360404001805b166a0c14213843104421d640a693090e862edc6858e0901da154c0348cf506ee01dc134846908fa14a202dc0670056348c670819b02021c5c0018ceb0816037402d8067084e4c2411488af0655016e00180dd044a083c3fb8067001e016c35384370ca616f46fb8aaf29060e62025c02b003603c469081d1080633acad98ce10816109c0538e130fc201e4223925504461132015c40300da00ac677886d19e100ae03a806d005634b402e8b3900fa0e6c06982230095034e0df801b177605ec437802f2b66029c03c8ce51a32166c5858ba9024615740a2407d80ea08640e08429117a01e41038210805700ac02ec22500ea012e03c859a805701d4015839b1f16086426f8429117a01e4145805d10da012c5fc402b80fa21b4015407d8bd601d4036801b10da2ef459d807d11ee049468380d326c6029c26440d38aa2158c09e407d82f606fc4b78dd72776556c0fe8ce71a22039c6af4075822601b603e806702ae006c03a80f3025601e437593af0912111c4d98185025200dc13e94b3064e01b417a81e703da076c3d593ed266604e406985fc825301e42238489275e019c4578311015a0db40d494e706ae0bcc5ef81cd025106161b282e7002e0c5c13e412b80ce07540f28225087a04a424481a105b21bfc53b870113ea590a079c19b00f901d603e80670256055c0df80750c6e) (ReplayFast.packedGroup 6 0x19c019804b019e00cc02582e100ce0d6cacd834d00ca051c112818b16d6031c03d80790066012c033834d05c20d6cacd8147031601941128b6b018e01ec89986a700160b8c5da802f009a0b2a03dc067002602341a783551f45012e01980670056100c0ae804b0d4e0b5c00882e306b60064009833300b70394523823f00b60a948f9833b23fd016e07281612039012e033802b0066016c014804b00f6022c1ae80bc811700ac033816d20f901ee033803300df077c193405b80ce00cc045815d021201ec0ec82428097019c06882a501ea0574201802b006600a402d804b2b120ccc83f801906aa05a4037405b80ce00cc06882a500560c4c02d81df1541034607a80670066022c0ae801b0806000c0158fc91c9606140f581d92b124ccc37b82d902121a6c07480d11fae10dc55783c310160a440c480a913d506160198fc900ce00ac03d8f9901d205b61aa858902d310f419340f580ce0574201802b00660aac15080f500f616741ae900681eb394c045802b03d60764ac493330dee04241a390068117022c07a82ab0542395203dc06702ba58bc320810900f61a8c2018003005600cc5b08169087a29dc0c788e50666006423b41698c82100c015806707ae0ed40c7416580224eba0b0c0e5079a0cec80a41599fe24014151902882af10f417040d181a208cc7e6414f9ca60ad47254105820a019a093d2050582459a07fcfc31f5a0d1c7d940b181fe02c203ac2e300cd00ce03a81dd03ce019c2228001164600ca03ac1270706071c201870300ea019c16c86a3029d054e3208012828b0cfc0054127815a049c0f0807503a605140a7d3fd0025051609381d303c6019c0f0814f1d4a4ccc1ab412780ce049c0568aa903b607b44d982270211049e03a812703da265c009412780ea561c009407580ce0b74056806702ba049c03a814103ba04f4221412780ea049c0ee8448824f1a8c03382d90dfe0b740ae807513ee1f9454f81270c8217dc41e93a711ca174c4f795be80eb000c0ed81e703da01d44d981092ace1a8c0939333274e174c4724075815a079c0f080748283248c005413d8016054c1ac403f807e05b2047c25b0bfe023a09ccd230ace2cea02bc05700a60192090c3250c5d046e32180e104b207d2082caad10163302048c3f9001502367f28ff70546405a005d6210015020e056831100c900fe0a0803380660aec15a82a321aa02b47d74033a1e60abc1548fb1015a435a005c02b000204e4046802b0066020c048810d00f21124170806700163a9400d81e303a64ccc12786eb007e03c62448292811b020c0198067005602b4188831700f2013416683910446087a041c11b010600cc033802b084e1b241b88079275e03c2041c033005608e2019c079006500de3358fd2806700cc01594b480670244086802b00f204f401982e50e061104173810504f609f43768080806704f403c8067005600cc0988b23087d00ce048810d027a04e4033803300be00dc07840338242024408681d303c602d409e807900ce00ac58f830107060e641928ee111362a1c1438c1b03e61bac0468083006504f603c8067027a02d40298c11061504f6033802b027a1c0c4bc86a70622005c1b281c713120b6209ec02b00f2110409c82ef0f4a1bac07840938d46142404941398056109c5cd409181220894095c02b0255048610c802b1285024659d8b3510c62cf4048874102410246033802b01222cc209ac4df185102365de8b3b18520234696412b80f21122005c14f015a002a023c047059d049e33481a881ab107c06a41178fee045a05fc0bf00cd022611a8088820f041c033411f84e60db208dc02b173502563df8094813b0e1404e41198632019a03dc07b00cd04261ab8066820b0cdc03340e7846e1ee412b400b8016039c15182b11dbd039e76c82a71e0d033e11c8311291d02561f28a10810f020c7498eab057a3a82041c083056a0b0c76f40839e0e0ae476c40339d5e3aac4238ea0805b133c397826280230c24355832306e222bc0268083014e2a7c00880952c821edc01680cf010e3cd471b80330271033e40290a9025605743bb86eb09ba049a043c3090106025451b96410cee001c1ca83710056021c18c8118810f00b404a9641146e029c4028083000e0e54191804d115e0dc401583090eee1bac140808709ba057408481bd219e434408d82e90e2640e2043c0a70dd61ddc0168805010622bc1848087219e08b48684087814e1bac3bb802d012a59043db80110d562a7c40288af06e20c24043822d1cd63e941528033212d021e01680952c821edc00886ab153e0dc418481351cde00ca016c0952c8219dc51b8083000e0dc4015833b010e0c64067802c810f0c244578083014e025451b96410056001c19d8087020a065c40283710eee1bac08f815d0212491c91f811b01cd047e00380a70dd61ddc18488af0106025451b964100560cec0438105100a0dc426e8157054a033c0a24105900a47c48f6812b02ba1ddc37584dd045a47ba043c095146e0c8c02680871eb102560b480a6810f00443558a9f01060c8c0268371146e59047b58e3b1e3a1edc1528f510067191c04a862e8023029c4028007072a0c8c0268033115e0dc401583090d5618640498181023e04ac0ae86eb09ba13c4140813d0676021c0088f591ed23d9478e845b054a)))) (q (q (ReplayFast.packedGroup 6 0x5bc0b8808f0096149c01e8473263a4f7c5b9847904a60464a0280028097006c1dc81df011e05c40b581d903d6079c2ff802b0136028403693df01be207c3b8804b0dca2a7c5f582530fca04643db8255280a24d406080af0c5e01dc109406d8fea1fec19887f50ba61734050809b0772006c088806d0c5e030426c80f104a90446b20811080db1fd400d81130dd612dc40b825d0dfe01b2089c7f70fea0934b178aa705320952088c3b90bfe2d941268277007904063fb8b0300c501ee984861b0fee0fbc136850c80c701ec984882f1bee1c140338111020208c403182908223019c984882f0c3637dc3828003001204440c080d92612121c0338df70e0a044a06cc6290656542406c86a90fc9044e39280b682234c244178df70e0a006c148407b80ce006c6fb9309105e18b4312861b0e0a01ec14841098e5e0a22080d3091bee1c1424386c9053e0b9207fc301024103f674181e91ce239e415a8e8081f703f4a1680fb243d03f6a1682bd0546479207dc2b1237d0276033840303d60e72023c04702750106008802b01c20274008802b13c2010451e40f581ea0d541a9907e81eb04bc85540e98cd20d12072c0f51ce5032e83b835d2275018603080ca80830d540204097812e070c4f080e9067a0afc159404781ca0a9c5234021835602d40108069160a011c1be837f032219340d1409d87a6027207ace8d068e39f2024c02b0092079c07f40b181621db2036c02b126a144403680af02020ce407d40b183be02c2036c51100d903260d5802b029203bcac487bf141a03241a981ba81df03bc4ca835506c503ce32196150a29010651d82b3008228e2010c01f004226e414e40ef86ba0852059c0b30055038609d80e1057e03960778ab480eb01d450140e181c20f32068c11301e63b92036c02b0b0e02bc03640cf8056257c197876c805f002c0174073816a0c041928c1a801301cc00480d1019e10f401581e103be01d60f7819d058d01ce07280d1019e0f543dc8003016e4b6c1e9806906020dd4321808903c2089428987e5012a04544aa4009887a03d407280d1019e000c3dc83d5005602dc0f081df03ca100c0348073058e00241ba808906a23a5403a40f581a200ac0ef843d1405039607280d1019e00ac21e80f50f9903de0f0814881cb077c06880cf01ca03d605b83d300d206ac1808375087a07940ea8089029602540e5862e81cb00ac0f08149033e2b6c1a49507057e4222068c0cf0006078406880e481df03bc1aa833b23e503be855833d213d034621e88af002200ac0ef80d113c2010415983551466423a072c011019e03940778a3b14720aca077c02b019e10f407289e106aa03bc0ef815481df27840158355002203bc7ce8373049a4af480040ef81ee1a8441f8793101a093471740e993c2025c3e882a7148a04fa072c003115e033c06840e181c2405419d901c81c30d541a4900881a3100c0f2839c808300ac15282bf0081033e21e800e81970d742ce4061856e0a841ae8f9a80834794020909b03be299a020c8af23be0d548e682731eae010413a826723c601848cd40c983ce073c0fd40c7876a001a004c623153e26cc9e24007818e1ddc3f085a10b16164c16d9567072a019c21e80a9000e079c201956b00ce00ac29180c9064e042416480bb06ce137472e8e7b022239cc73d8e87047a08ec187800908c9031eab383950232079c033843d000e148a05cc1271ffd022e51482568103190c1c5401da9fa05c467c801d02c50196070811b02de019203dc64f0d460a241bc4079ab564c3203ac301019500f62ed803d2785014e029807480c708c4355814c809709dc03c4035811600d415d82c11d2500ee01d80b9109601ec03180670096100c21e81df03c2006c01586eb275e0cb40088be90506063c54387030251012e05c884b00c60004033800b07e60fe45008b4a807702e44b380b91096018c03d80670dd60ed49d78447002209f417a82e70f4a1eac025857700661ca439780670dd6259c1da93af0256100c0b280fd00760a0c30980e701024dfc14e818e8173212c14b407b90960a5c425806300f60edc111806727be4f74375896727da1fd40f380112c5e2a1c12a407b844605c49f6407984e6208a019c07b0e0600cc03380790056000c20182d102ba0b641b286a70d4a0dd405c843d017a28440248017087a02ec01381eb254e0c840bb822f041e0edc09b40bd8152004a05cc07b00f2100c033870305b20dd4353830102ba0b4401580ef04921db40898a0d03be166c508408b829e00d203cc07900f61c0c033815d05ba0b6435386a3088204f40a0407980f61c0c019806700f2004c1da83a70c82087416e82d9071227dc353869b2a96170c7e9808d13fe10ec045408d8b16019c1b380a91421022e0338aad03f22c6c0828001019a21041a1945f0a4101ee019804b05c201ec03383092b5602e404682d3011602f47cd83410016019c02580bd00660b8403d83092b5602e404682d301163e6c1a08fe10d4e0d7c0ac8789005d02f603382dd00ce00cc02582e100f60c24ad580b9011a0aec147800a811b012c000408b8096019c04582a30001022e045804b00660b8403d8067061256ac05c8ff5011a0b7205cc06705f602e417c408d8066019c02582e100f60c240458f9d1ff20d04005408b8096019c157800080f7) (q (ReplayFast.packedGroup 6 0x396c01a870305b2009c011824b020e00a44618003049658bc3db930c8053000c184801f05c21c0c351864305b1008e0018309003e0b8438186a305b200d472d80230c861c0c18c86a300da109c144402780060c2400f82e10e060c6401a8e5b0b42009c04687b706cd009e0018309003e0b8438186a305b2009c27885a1006a396c4618441009e0ed4a004027800616842d187030d460b6428781070c922aac4fe4021800602e415a82bb1fa9007e184801f0d461c0c02582d90a0613e401086730ec21b543ef40218006077405a8309052a03f200fc1dd002d0066001869d052a039c1f5401780062aa2004c00305ca000c00a80b51dc2021c004830d0c86005c0eb81dd28ca03fa00bc003002a00241868643010e3b8405a8145002e0a7c07f86772585005e0018141028a0054004830d010e3b8432183e507c60d2c0da40098006005402881450282000c05a801900121114028805503c606d200ac0030d91004600182e4801f000c000400986fa0f7419a86770539001e03981308007000c00380670022007c18b8009001d000e003801f00ce0c5c0268011062202b4001802b0042100c004803300b61ca417880d3004e00540038067062e00440048a2a802b019c00380110056000c18880ad062e002402d82f11f1606ac0198643002e00540ea930302160352013c2252bd10086003801f0d4e006c144806700220c440568003005610dc13582ff00b5007e033802103ce007c21e80030f61008600f843d00061ec400381510025007e0038011000600ac00f8041008e100c0f08a2b05e1007e0f380070022000c015809708060dba006c641003e05cc006401f838a500a006c58b27e212fc03e85f904c21772003c0070006077c0f3801e800f001c0018067087a009c003843d00ce000c4ef8007087a019c0018327001a00843f0863f13ee1edc27c85090b4e076c4fa400d88060032013c03313bd00360068021876a001a006c00d0312001c21b843d001a006c0158013074e03e40668043081600f200fc32700cd00360338007000610f44ef8007086e10f400f800d003600cc0848643070227dc0108997022e194a010c013000d007e0ef81e700060c9a006c007086e0402003c0670006003412a8033001e1ca4397806f000d003601581e703c204b40068003006602da006c1e103ce07b4015800d0126050a006c003016d001e001858904aa00ac0c78007005203d4030835501090026019868f0025001e4fe800717d5000e03380030012100c1c14009800600cc32384030c860d9401380bb001210f40f8800d0042007ca41822f041e04da00fc021001a000c20180090c8e00cc321843d03e2031c1b280bb003e53f42d2814b17be0a5c9bf81cc8043000c20180090c8e00cc321843d03e2031c1628365002e25e405d801f06021c0c00d802b00620eaca45948300d2162ca7885f70b7a13ec23d82932b76039426a400d8006100c00486470066190c21e81f1018e10dc1b2801b001a00c403d9482801b000c20183650012191c0198643087a07c40638437003605341ba86a5001a10dc1d4955329060bac02e8320801b100c00480bd013e00ac06d83150026000c01986430e06100c1808009086e02f4123801b029a1a9434d83750cd6191c21e81f1018e056c1b2801712f202ec05284dd0056164c19085c728ba216c7c082eb021a003411d802123da3fd496b85e880430adc80a8fdd1f1e03ac65b400da09645ec8a4915f01d645da004c0030066006c007872f05aa0024001840306ca005c4bc870300560254ab580b08013000c019800f0e5e100c1b2801712f2009c18086430c8e1c0c00d89f50ad600244d9806d255617542e98931001a00840358007030e1e8c9ed402180561f840668397034e088c0b881b0801b107c1c640098006100c1b2801712f200cc3218703005602cc1b485d50ba60344034841f1441001e00d800d0bee022a001c0070006100c180800900420934038802b019205f2010c3b500050026003801103920044003802b004201d40f58008804300442018301000e00ac96d8be906ea1ee41ea82c70112284405581bb06a2282c05140098022100c1808007005601d450481df03b207cc223870b084e55aa003c003005602d408e8007086e0f4421c8193060230643348069068a079c0f681db02fa07ccaab8a0305720822003c00303c205e2001c403000e030c39281e10cd2559c1a2800300d20122001c00703c2079c20187250cee559c33483450012111c0ed8b0501860124010837f26b20c0c1228002801310dc20f80ce800f00ac0038059086e107c177806902fa03844578373013a1e94001400788060c043f095670b16190416f829d004e4aac003806d133202a4417800300120362003c0a70056282421e800704150166201807703be07ac223808f05da0c1c02c8013053a000c08780bd2b1a4a9a047c20d00ed010e0218dbe80ef00ac03b8447008203bc07b4077887a072445780f30349016618088af00b2145405a830a80e30dcc020406d853a55ac18092d880971a8c381847a807b032c86f4031877200f401893dd16ca4fac0048066806300f41dc80c500ce047c04c803d27ea0ee42ff801b0056012c9ef800900e2108407681830062003c00180d700e9012e01e83b904464faa01ec3b90bfe006c0ef81e703d6) (ReplayFast.packedGroup 5 0x400380170876000c03381dd003600d4012802303a6078c0a5938d1066171c1a5800a80470ed4003401b802e077400380330a12019c1c08166802f519400040158006005401980070002005c21d8157005614240ee883502ce00ca00bc003002e019a00ac00300290036480831b08da0c32003cc1100010016714817518c1000e033800d000a000c02986690326008a001c00d000a019c00180e90325000e006843b00ce00dc0078027000a006c1a2800f0d56001c1a78002806f02b4002401b883a0002006c067000a006c006801303ba0542001c00301f500d60018086805f000c082402b800600e2014c003155900960018ee0803b000c0fb401b80061112006c003088100160018001163e000400683a700090036001843b02a627fa002c0030036019c13a8001001a071c0028239115e08c4222822509524c3403c92f70a2a1c2c41a83090522004c0a586c70f4a06643d6401b80ce22bc17c80130c82125c2d6803705c500360018067115e20cc331841d259250c42e387fd08823f4c005d4db0025001e00580e2800b000c03380330622020418b40018006019c0028001000e33ac1fb8d22800f0fe41f98d9a800b0014033800710de00ba003c3f9001d00160028007001a00745eb400d800a003400d813500060094033401d876600aa00dc00300ce00945de400d800a019c006820f007a2ef2006c003037e001c002801b00ce003c1f9802f0272087c4348d310c9e0ef4673840b02fe2ea468d858b0c8200740b881170bf200341c38064800f000c002806704462ef40128bd6800b001400581251a56109c031400580060004001800500ce0fcc00380330052020c1128123169500a6001803300ce0fcc01a8b4b024600a401f4035800600cc033822501ba040c014c003070601141b2400780ce0014003800300ce0fcc0bd85ed003602fc1c889ef08820d845a584091b4a048c6c186351b0e25bc4b889731bae181c49e88b503fe3624216860f00fe4e246bc802905590016001801b006a010410c8057000901060338c29187a00f61f9800e806b000c01a8067008200f40128c28800f000c17286c9010e3b84003403d80ce00d401e404180ce30f401ec219000604c201ac003032a006c03380330c8600f46788c3d0ca208647c581c103f208ac21480350106185c0af87d52ad6446201ec0030066019c0128003003600bc6148219045610a40994035800600cc32186510432070430b9332806300ec5c3402b80061122013c02705620a8c8fe402991ca1ba42fd89a50ae209c4354824c804f46c415e91cc8047000c01f402180060084588401f80061a8c184801f05c2))) (q (ReplayFast.packedGroup 3 0x4458d801703ba078c0e380070446086411a8023000a069c0218175001a14241328dff0bde371c4808012801b002c000801500222c6c00b80030432008c02181750446069c00281dd00ce002444d8dff0bde1f840068dc68023000c0038017001e002c00081c7043210ec00a823500ce004401987030212190c00e801f0052210400d8023000a010c01781750f4600840168dff0a9a371c2d280128037000c0038017001e019c0088001038e00cc321801d003e00a44208015046a002c21d81090061002e00a8007002e000c00580110e0600cc033800f000208640e38643003a007c0148dcf108200bc1da80048017) (q (ReplayFast.packedGroup 1 0xe00580150002004405a80170006001c0e3843b00ce0014019805f00120a6c1da8067000209bca04801904fd0016005800f00ce024400580150002) (ReplayFast.packedGroup 0 0x2089400b400180ce0004005800f1636000c01d8091170d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40236 : (runProg 6 (evenMask 217) (s40236,get4 s40236 0) p40236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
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
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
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
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h84 h87 h90 h96 h112 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u96 (R u87 (R u84 Z1232 84) 87) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u107 Z3044 107),(R Z6977 u88 88),(R u1 Z3 1)⟩,⟨(R Z748 u16 16),Z4111,(R Z7652 u88 88),(R Z748 u16 16)⟩,⟨(R u96 Z1547 96),(R Z5050 u112 112),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2294 u112 112),(R Z5846 u112 112),(R Z2294 u112 112),(R Z2294 u112 112)⟩⟩,⟨⟨(R Z162 u20 20),Z3326,Z7191,(R Z162 u20 20)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4512,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u43 Z1801 43),Z5448,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2520 113),(R Z6258 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3574,(R Z7330 u16 16),(R u87 Z340 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z4732 u126 126),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1984,(R (R Z5627 u90 90) u112 112),Z1984,Z1984⟩,⟨(R u113 Z2713 113),Z6582,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3773,Z7449,(R u43 Z532 43)⟩,⟨Z1389,Z4900,Z1389,Z1389⟩,⟨Z2098,Z5728,Z2098,Z2098⟩,⟨(R u64 Z2845 64),Z6857,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3102,Z7002,(R u65 Z25 65)⟩,⟨(R u78 Z814 78),(R Z4319 u90 90),(R Z7685 u88 88),(R u78 Z814 78)⟩,⟨(R u96 Z1604 96),(R Z5241 u90 90),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u109 Z2321 109),(R Z5862 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3395,(R Z7228 u88 88),(R u84 Z187 84)⟩,⟨Z1096,(R Z4604 u112 112),Z1096,Z1096⟩,⟨Z1853,Z5475,Z1853,Z1853⟩,⟨(R u113 Z2552 113),Z6314,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z372,Z3610,(R Z7354 u16 16),Z372⟩,⟨Z1275,Z4805,Z1275,Z1275⟩,⟨Z2008,(R (R Z5644 u90 90) u112 112),Z2008,Z2008⟩,⟨Z2756,Z6724,Z2756,Z2756⟩⟩,⟨⟨(R Z590 u16 16),Z3825,Z7529,(R Z590 u16 16)⟩,⟨(R (R Z1435 u20 20) u32 32),Z4959,(R (R Z1435 u20 20) u32 32),(R (R Z1435 u20 20) u32 32)⟩,⟨Z2200,(R Z5748 u126 126),Z2200,Z2200⟩,⟨Z2872,Z6907,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3171 64),(R Z7057 u16 16),(R u1 Z42 1)⟩,⟨(R Z905 u20 20),(R Z4426 u90 90),Z7718,(R Z905 u20 20)⟩,⟨(R (R u96 (R Z1673 u88 88) 96) u128 128),Z5282,(R (R u96 (R Z1673 u88 88) 96) u128 128),(R (R u96 (R Z1673 u88 88) 96) u128 128)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6006,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3463,Z7255,(R u65 Z239 65)⟩,⟨Z1112,(R Z4656 u112 112),Z1112,Z1112⟩,⟨Z1886,(R Z5494 u112 112),Z1886,Z1886⟩,⟨(R u113 Z2614 113),Z6414,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3675,(R Z7388 u16 16),(R Z402 u88 88)⟩,⟨Z1313,(R Z4844 u112 112),Z1313,Z1313⟩,⟨Z2050,(R Z5678 u126 126),Z2050,Z2050⟩,⟨(R Z2786 u126 126),(R Z6773 u16 16),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3873,Z7578,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1471,Z4993,Z1471,Z1471⟩,⟨(R u107 Z2226 107),Z5806,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,(R Z6929 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3266 64),Z7140,(R u1 Z91 1)⟩,⟨(R u87 (R u84 Z968 84) 87),(R (R Z4461 u90 90) u126 126),Z7776,(R u87 (R u84 Z968 84) 87)⟩,⟨Z1754,(R Z5310 u126 126),Z1754,Z1754⟩,⟨(R u49 Z2497 49),Z6134,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3517,(R Z7300 u16 16),(R u78 Z291 78)⟩,⟨(R Z1144 u88 88),(R Z4695 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1955,(R (R Z5593 u90 90) u112 112),Z1955,Z1955⟩,⟨(R u84 Z2667 84),(R Z6480 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z475,Z3721,(R Z7424 u88 88),Z475⟩,⟨Z1330,(R Z4881 u126 126),Z1330,Z1330⟩,⟨Z2066,(R Z5698 u112 112),Z2066,Z2066⟩,⟨(R u87 Z2820 87),(R Z6825 u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 Z711 78),(R Z4032 u112 112),Z7619,(R u78 Z711 78)⟩,⟨Z1507,Z5028,Z1507,Z1507⟩,⟨(R u43 Z2243 43),Z5827,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2995 u90 90) u126 126),(R Z6959 u88 88),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3059 64),Z6982,(R u1 Z8 1)⟩,⟨Z758,Z4118,(R Z7656 u88 88),Z758⟩,⟨Z1572,(R Z5054 u126 126),Z1572,Z1572⟩,⟨(R u45 Z2301 45),(R Z5850 u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3351,Z7198,(R Z167 u20 20)⟩,⟨Z1062,(R Z4534 u112 112),Z1062,Z1062⟩,⟨(R u107 Z1819 107),(R Z5452 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2524 49),(R Z6278 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3582,(R (R Z7335 u16 16) u88 88),(R u87 Z346 87)⟩,⟨(R (R (R Z1223 u20 20) u23 23) u32 32),Z4747,(R (R (R Z1223 u20 20) u23 23) u32 32),(R (R (R Z1223 u20 20) u23 23) u32 32)⟩,⟨Z1988,(R Z5631 u90 90),Z1988,Z1988⟩,⟨(R u113 Z2720 113),Z6587,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3795,Z7455,(R u107 Z548 107)⟩,⟨Z1407,Z4922,Z1407,Z1407⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5736 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z2849 64),Z6871,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u45 Z3108 45),Z7006,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4350 u112 112),Z7693,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1608 96),(R (R Z5245 u90 90) u126 126),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u109 Z2325 109),(R (R Z5866 u112 112) u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3415,(R Z7234 u88 88),(R u1 Z200 1)⟩,⟨Z1100,(R Z4616 u126 126),Z1100,Z1100⟩,⟨Z1862,(R Z5479 u126 126),Z1862,Z1862⟩,⟨(R u113 Z2556 113),Z6328,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3633,(R Z7363 u16 16),(R Z379 u16 16)⟩,⟨Z1280,Z4810,Z1280,Z1280⟩,⟨Z2020,(R (R Z5648 u90 90) u126 126),Z2020,Z2020⟩,⟨Z2763,Z6742,Z2763,Z2763⟩⟩,⟨⟨Z605,Z3847,Z7535,Z605⟩,⟨(R u96 Z1445 96),Z4963,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2204,(R Z5752 u126 126),Z2204,Z2204⟩,⟨(R (R Z2890 u88 88) u128 128),Z6913,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3183,(R Z7066 u16 16),(R u65 Z62 65)⟩,⟨(R u84 Z921 84),(R Z4442 u90 90),Z7725,(R u84 Z921 84)⟩,⟨(R (R u96 (R Z1677 u88 88) 96) u128 128),(R Z5290 u126 126),(R (R u96 (R Z1677 u88 88) 96) u128 128),(R (R u96 (R Z1677 u88 88) 96) u128 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6040 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z268 u14 14),Z3488,Z7261,(R Z268 u14 14)⟩,⟨Z1126,Z4664,Z1126,Z1126⟩,⟨Z1890,Z5498,Z1890,Z1890⟩,⟨Z2649,Z6426,Z2649,Z2649⟩⟩,⟨⟨Z406,Z3684,Z7400,Z406⟩,⟨Z1317,(R Z4854 u112 112),Z1317,Z1317⟩,⟨Z2054,Z5684,Z2054,Z2054⟩,⟨Z2804,Z6787,Z2804,Z2804⟩⟩,⟨⟨(R u109 Z659 109),Z3878,Z7586,(R u109 Z659 109)⟩,⟨Z1489,(R Z5000 u126 126),Z1489,Z1489⟩,⟨(R u107 Z2230 107),(R Z5810 u112 112),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2958,(R Z6934 u88 88),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 Z3272 64),Z7160,(R u65 Z115 65)⟩,⟨(R u84 Z1018 84),(R Z4466 u90 90),Z7780,(R u84 Z1018 84)⟩,⟨Z1769,(R Z5432 u90 90),Z1769,Z1769⟩,⟨(R u113 Z2507 113),Z6200,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z304,Z3545,(R Z7304 u16 16),Z304⟩,⟨(R u87 Z1186 87),(R (R Z4704 u112 112) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1964,(R Z5597 u90 90),Z1964,Z1964⟩,⟨Z2671,Z6512,Z2671,Z2671⟩⟩,⟨⟨(R Z485 u14 14),Z3739,(R Z7429 u88 88),(R Z485 u14 14)⟩,⟨Z1361,Z4888,Z1361,Z1361⟩,⟨Z2072,Z5702,Z2072,Z2072⟩,⟨Z2827,Z6834,Z2827,Z2827⟩⟩,⟨⟨(R u78 Z715 78),(R Z4044 u126 126),(R Z7634 u88 88),(R u78 Z715 78)⟩,⟨Z1514,Z5038,Z1514,Z1514⟩,⟨(R u43 Z2247 43),(R Z5831 u112 112),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2999,Z6963,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z3069 64),Z6987,(R u1 Z14 1)⟩,⟨Z774,Z4212,(R Z7665 u88 88),Z774⟩,⟨Z1591,Z5210,Z1591,Z1591⟩,⟨(R u45 Z2311 45),(R Z5854 u112 112),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z176,Z3359,Z7216,Z176⟩,⟨Z1067,Z4542,Z1067,Z1067⟩,⟨Z1837,Z5458,Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z6300,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z356,Z3593,(R (R Z7339 u16 16) u88 88),Z356⟩,⟨(R (R Z1227 u20 20) u32 32),Z4769,(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨Z1992,(R (R Z5636 u90 90) u126 126),Z1992,Z1992⟩,⟨Z2734,Z6596,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z557 107),Z3811,Z7459,(R u107 Z557 107)⟩,⟨Z1411,(R Z4932 u112 112),Z1411,Z1411⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5740,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u64 Z2854 64),Z6891,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3145 109),Z7027,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4358,Z7701,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1613 87),Z5255,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2329,Z5870,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z221 65),Z3432,Z7242,(R u65 Z221 65)⟩,⟨Z1104,Z4626,Z1104,Z1104⟩,⟨Z1875,Z5484,Z1875,Z1875⟩,⟨Z2575,Z6344,Z2575,Z2575⟩⟩,⟨⟨Z384,Z3641,(R Z7367 u16 16),Z384⟩,⟨(R Z1304 u90 90),(R Z4827 u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2032,(R (R Z5652 u90 90) u126 126),Z2032,Z2032⟩,⟨Z2773,Z6755,Z2773,Z2773⟩⟩,⟨⟨Z614,Z3858,(R Z7568 u88 88),Z614⟩,⟨Z1449,(R Z4980 u90 90),Z1449,Z1449⟩,⟨(R u43 Z2212 43),Z5793,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3237,Z7098,(R u65 Z66 65)⟩,⟨Z936,(R (R Z4451 u90 90) u112 112),Z7738,Z936⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5302,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6052,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z273 u14 14),Z3495,Z7283,(R Z273 u14 14)⟩,⟨Z1130,(R Z4674 u112 112),Z1130,Z1130⟩,⟨(R u109 Z1924 109),(R Z5502 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2653 u20 20),Z6442,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u65 Z437 65),Z3708,Z7412,(R u65 Z437 65)⟩,⟨Z1321,Z4869,Z1321,Z1321⟩,⟨Z2058,Z5689,Z2058,Z2058⟩,⟨(R Z2811 u23 23),Z6807,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u78 Z698 78),Z3885,Z7598,(R u78 Z698 78)⟩,⟨Z1494,(R Z5007 u112 112),Z1494,Z1494⟩,⟨(R u107 Z2235 107),(R Z5814 u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2968,Z6938,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 Z3281 64),(R Z7177 u16 16),(R u65 Z125 65)⟩,⟨(R u84 Z1025 84),(R Z4494 u112 112),Z7785,(R u84 Z1025 84)⟩,⟨Z1775,(R (R Z5438 u90 90) u112 112),Z1775,Z1775⟩,⟨(R u113 Z2511 113),(R Z6234 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z318,Z3553,(R Z7311 u16 16),Z318⟩,⟨(R u87 Z1190 87),Z4720,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1972,(R (R Z5606 u90 90) u126 126),Z1972,Z1972⟩,⟨Z2675,Z6548,Z2675,Z2675⟩⟩,⟨⟨(R u78 Z498 78),Z3759,Z7435,(R u78 Z498 78)⟩,⟨Z1371,(R Z4892 u126 126),Z1371,Z1371⟩,⟨Z2081,Z5706,Z2081,Z2081⟩,⟨(R u87 Z2832 87),Z6842,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 Z719 78),Z4064,(R Z7639 u88 88),(R u78 Z719 78)⟩,⟨Z1519,(R Z5042 u112 112),Z1519,Z1519⟩,⟨(R u43 Z2251 43),(R Z5835 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3018 43),Z6968,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3093,Z6995,(R u65 Z21 65)⟩,⟨(R u96 (R u78 Z806 78) 96),(R Z4246 u126 126),(R Z7679 u88 88),(R u96 (R u78 Z806 78) 96)⟩,⟨(R u96 (R u87 Z1600 87) 96),Z5218,(R u96 (R u87 Z1600 87) 96),(R u96 (R u87 Z1600 87) 96)⟩,⟨(R u109 Z2315 109),(R Z5858 u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3378,Z7222,(R u84 Z181 84)⟩,⟨(R u87 Z1082 87),Z4550,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1847,(R Z5462 u126 126),Z1847,Z1847⟩,⟨(R u49 Z2532 49),Z6308,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z363,Z3601,(R Z7344 u16 16),Z363⟩,⟨Z1260,Z4783,Z1260,Z1260⟩,⟨Z1996,(R Z5640 u90 90),Z1996,Z1996⟩,⟨Z2750,Z6718,Z2750,Z2750⟩⟩,⟨⟨(R Z586 u16 16),Z3818,Z7492,(R Z586 u16 16)⟩,⟨Z1417,(R Z4953 u90 90),Z1417,Z1417⟩,⟨Z2177,(R Z5744 u112 112),Z2177,Z2177⟩,⟨Z2859,Z6902,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3153 u126 126),Z7049,(R u1 Z38 1)⟩,⟨Z883,Z4366,Z7710,Z883⟩,⟨(R u96 Z1654 96),Z5264,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u45 Z2334 45),Z5978,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3437,Z7250,(R u65 Z231 65)⟩,⟨Z1108,Z4640,Z1108,Z1108⟩,⟨Z1881,Z5490,Z1881,Z1881⟩,⟨(R u49 Z2588 49),(R Z6402 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z392,Z3652,(R Z7373 u16 16),Z392⟩,⟨Z1309,(R Z4835 u90 90),Z1309,Z1309⟩,⟨Z2046,(R Z5661 u126 126),Z2046,Z2046⟩,⟨(R Z2782 u126 126),(R Z6766 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z618,Z3863,(R Z7572 u88 88),Z618⟩,⟨(R u84 Z1459 84),(R Z4987 u90 90),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u43 Z2222 43),(R Z5800 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2928 113),(R Z6925 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3261 u128 128),Z7128,(R u65 Z70 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z4457 u90 90),Z7764,(R (R Z959 u20 20) u23 23)⟩,⟨Z1743,(R Z5306 u112 112),Z1743,Z1743⟩,⟨(R u49 Z2491 49),Z6066,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u78 Z284 78),Z3501,(R Z7296 u16 16),(R u78 Z284 78)⟩,⟨Z1140,(R Z4688 u126 126),Z1140,Z1140⟩,⟨(R u109 Z1936 109),(R Z5506 u126 126),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2662,(R Z6458 u88 88),Z2662,Z2662⟩⟩,⟨⟨Z455,Z3715,Z7417,Z455⟩,⟨Z1325,Z4875,Z1325,Z1325⟩,⟨Z2062,(R Z5693 u112 112),Z2062,Z2062⟩,⟨Z2816,(R Z6818 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u78 Z703 78),(R Z4000 u90 90),Z7602,(R u78 Z703 78)⟩,⟨Z1500,Z5011,Z1500,Z1500⟩,⟨(R u107 Z2239 107),(R Z5821 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2975,Z6942,Z2975,Z2975⟩⟩⟩,⟨⟨⟨Z146,Z3320,(R Z7184 u16 16),Z146⟩,⟨(R u84 Z1035 84),Z4502,Z7791,(R u84 Z1035 84)⟩,⟨Z1781,(R Z5442 u90 90),Z1781,Z1781⟩,⟨(R u113 Z2516 113),(R (R Z6246 u16 16) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z331,Z3566,(R Z7323 u16 16),Z331⟩,⟨(R u87 Z1194 87),(R Z4724 u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1979,(R Z5622 u90 90),Z1979,Z1979⟩,⟨(R u49 Z2688 49),Z6572,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z512,Z3764,Z7440,Z512⟩,⟨Z1383,(R (R Z4896 u112 112) u126 126),Z1383,Z1383⟩,⟨Z2088,(R Z5723 u126 126),Z2088,Z2088⟩,⟨Z2841,Z6851,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z723 78),(R Z4104 u112 112),(R Z7645 u88 88),(R u78 Z723 78)⟩,⟨Z1537,Z5046,Z1537,Z1537⟩,⟨(R u107 Z2272 107),(R Z5841 u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3033 107),(R Z6973 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3047,(R Z6978 u88 88),(R u1 Z4 1)⟩,⟨(R Z749 u16 16),Z4112,(R Z7653 u88 88),(R Z749 u16 16)⟩,⟨(R u96 (R u78 Z1548 78) 96),Z5051,(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u45 Z2297 45),Z5847,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3327,Z7192,(R Z164 u20 20)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4520,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u43 Z1804 43),(R Z5449 u112 112),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2521 113),(R Z6260 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3575,(R (R Z7332 u16 16) u88 88),(R u87 Z342 87)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4736,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z1985,(R Z5628 u90 90),Z1985,Z1985⟩,⟨(R u113 Z2714 113),Z6584,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3774,Z7451,(R u107 Z542 107)⟩,⟨Z1390,(R Z4901 u126 126),Z1390,Z1390⟩,⟨(R Z2099 u112 112),(R Z5730 u126 126),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2846,Z6863,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3103 u128 128),Z7003,(R u65 Z26 65)⟩,⟨(R u96 (R u78 Z815 78) 96),Z4337,Z7688,(R u96 (R u78 Z815 78) 96)⟩,⟨(R u96 Z1605 96),(R (R Z5242 u90 90) u112 112),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u109 Z2322 109),(R Z5863 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z189,Z3399,(R Z7229 u88 88),Z189⟩,⟨Z1097,Z4608,Z1097,Z1097⟩,⟨Z1856,(R Z5476 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z6315,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3613,(R Z7358 u16 16),(R Z375 u16 16)⟩,⟨Z1276,Z4807,Z1276,Z1276⟩,⟨Z2015,(R (R (R Z5645 u90 90) u112 112) u126 126),Z2015,Z2015⟩,⟨Z2757,Z6725,Z2757,Z2757⟩⟩,⟨⟨(R Z591 u16 16),Z3830,Z7532,(R Z591 u16 16)⟩,⟨(R (R Z1438 u20 20) u32 32),Z4960,(R (R Z1438 u20 20) u32 32),(R (R Z1438 u20 20) u32 32)⟩,⟨Z2201,Z5749,Z2201,Z2201⟩,⟨Z2878,Z6908,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3173 64),(R Z7058 u16 16),(R u1 Z43 1)⟩,⟨(R Z906 u20 20),(R Z4434 u90 90),Z7719,(R Z906 u20 20)⟩,⟨(R (R u96 Z1674 96) u128 128),Z5284,(R (R u96 Z1674 96) u128 128),(R (R u96 Z1674 96) u128 128)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6008,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z247,Z3464,Z7258,Z247⟩,⟨Z1113,Z4658,Z1113,Z1113⟩,⟨Z1887,Z5495,Z1887,Z1887⟩,⟨Z2626,Z6416,Z2626,Z2626⟩⟩,⟨⟨(R Z403 u88 88),Z3677,(R Z7393 u16 16),(R Z403 u88 88)⟩,⟨Z1314,Z4845,Z1314,Z1314⟩,⟨Z2051,Z5681,Z2051,Z2051⟩,⟨Z2787,(R Z6775 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3874,Z7581,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1477,(R Z4997 u112 112),Z1477,Z1477⟩,⟨(R u107 Z2227 107),(R Z5807 u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,(R Z6930 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3267 64),Z7141,(R u1 Z100 1)⟩,⟨(R u87 (R u84 Z969 84) 87),(R (R Z4462 u90 90) u126 126),Z7777,(R u87 (R u84 Z969 84) 87)⟩,⟨Z1755,Z5311,Z1755,Z1755⟩,⟨(R u49 Z2499 49),Z6174,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3519,(R Z7301 u16 16),(R u78 Z293 78)⟩,⟨(R Z1145 u88 88),(R Z4696 u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,(R Z5594 u90 90),Z1956,Z1956⟩,⟨Z2668,Z6494,Z2668,Z2668⟩⟩,⟨⟨Z479,Z3722,(R Z7425 u88 88),Z479⟩,⟨Z1331,Z4885,Z1331,Z1331⟩,⟨Z2067,(R Z5699 u112 112),Z2067,Z2067⟩,⟨Z2821,Z6830,Z2821,Z2821⟩⟩,⟨⟨(R u78 Z712 78),Z4036,Z7623,(R u78 Z712 78)⟩,⟨Z1509,(R Z5031 u112 112),Z1509,Z1509⟩,⟨(R u43 Z2244 43),(R Z5828 u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2996 u90 90),Z6960,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3063 64),Z6983,(R u1 Z9 1)⟩,⟨Z767,Z4120,(R Z7657 u88 88),Z767⟩,⟨Z1584,Z5055,Z1584,Z1584⟩,⟨(R u45 Z2306 45),Z5851,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z172,Z3352,Z7200,Z172⟩,⟨(R Z1063 u23 23),(R Z4536 u112 112),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1827 107),Z5453,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2525 49),(R Z6280 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z348,Z3585,(R (R Z7336 u16 16) u88 88),Z348⟩,⟨(R (R Z1224 u20 20) u23 23),Z4748,(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨Z1989,(R (R Z5633 u90 90) u112 112),Z1989,Z1989⟩,⟨(R u113 Z2725 113),Z6588,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3799,Z7456,(R u107 Z551 107)⟩,⟨Z1408,Z4928,Z1408,Z1408⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5737,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z2851 64),Z6872,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 Z3115 45),Z7007,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4352 u112 112),Z7695,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1609 87),(R Z5246 u90 90),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2326 109),(R Z5867 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3417,(R Z7236 u88 88),(R u1 Z206 1)⟩,⟨Z1101,Z4618,Z1101,Z1101⟩,⟨Z1863,Z5480,Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z6334,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z380,Z3635,(R Z7364 u16 16),Z380⟩,⟨Z1293,(R Z4811 u126 126),Z1293,Z1293⟩,⟨Z2021,(R Z5649 u90 90),Z2021,Z2021⟩,⟨Z2764,Z6751,Z2764,Z2764⟩⟩,⟨⟨Z608,Z3848,Z7536,Z608⟩,⟨(R u96 Z1446 96),(R Z4964 u126 126),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2205,Z5789,Z2205,Z2205⟩,⟨(R (R Z2891 u88 88) u128 128),Z6915,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3211,Z7071,(R u65 Z63 65)⟩,⟨(R u84 Z922 84),(R Z4448 u90 90),Z7728,(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5298 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6042,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3489,Z7262,(R Z269 u14 14)⟩,⟨Z1127,(R Z4666 u126 126),Z1127,Z1127⟩,⟨(R u45 Z1892 45),(R Z5499 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2650 u20 20),Z6430,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u1 Z414 1),Z3688,Z7402,(R u1 Z414 1)⟩,⟨Z1318,(R Z4857 u126 126),Z1318,Z1318⟩,⟨Z2055,(R Z5685 u126 126),Z2055,Z2055⟩,⟨Z2808,Z6797,Z2808,Z2808⟩⟩,⟨⟨(R u109 Z660 109),Z3880,Z7588,(R u109 Z660 109)⟩,⟨Z1490,Z5001,Z1490,Z1490⟩,⟨(R u107 Z2232 107),Z5811,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2959,Z6935,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z3275 64),(R Z7173 u16 16),(R u65 Z116 65)⟩,⟨(R u84 Z1019 84),(R Z4468 u90 90),Z7782,(R u84 Z1019 84)⟩,⟨Z1771,(R Z5434 u90 90),Z1771,Z1771⟩,⟨(R u113 Z2508 113),Z6208,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z305,Z3546,(R Z7305 u16 16),Z305⟩,⟨(R u87 Z1187 87),(R Z4708 u112 112),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1965,(R (R Z5603 u90 90) u112 112),Z1965,Z1965⟩,⟨(R u84 Z2672 84),Z6520,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u78 Z486 78),Z3741,(R Z7430 u88 88),(R u78 Z486 78)⟩,⟨Z1362,(R Z4889 u112 112),Z1362,Z1362⟩,⟨Z2076,(R Z5703 u126 126),Z2076,Z2076⟩,⟨(R u87 Z2828 87),Z6835,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 Z716 78),Z4046,(R Z7635 u88 88),(R u78 Z716 78)⟩,⟨Z1515,Z5039,Z1515,Z1515⟩,⟨(R u43 Z2248 43),Z5832,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3005 43),Z6964,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3070 64),Z6988,(R u1 Z18 1)⟩,⟨Z775,(R Z4236 u112 112),(R Z7671 u88 88),Z775⟩,⟨(R (R Z1594 u23 23) u32 32),Z5213,(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,⟨(R u45 Z2312 45),(R (R Z5855 u112 112) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3372,Z7217,(R u84 Z177 84)⟩,⟨(R Z1068 u23 23),Z4544,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1840,(R Z5459 u112 112),Z1840,Z1840⟩,⟨(R u49 Z2529 49),(R Z6302 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z357,Z3595,(R (R Z7340 u16 16) u88 88),Z357⟩,⟨Z1254,(R Z4779 u112 112),Z1254,Z1254⟩,⟨Z1993,(R Z5637 u90 90),Z1993,Z1993⟩,⟨Z2744,Z6696,Z2744,Z2744⟩⟩,⟨⟨Z559,Z3813,Z7464,Z559⟩,⟨Z1412,Z4934,Z1412,Z1412⟩,⟨Z2155,(R Z5741 u126 126),Z2155,Z2155⟩,⟨(R u64 Z2855 64),Z6892,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨Z35,(R u109 Z3147 109),Z7032,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4360,Z7703,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1616 87),(R Z5256 u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2330 45),(R Z5871 u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3433,Z7244,(R u65 Z225 65)⟩,⟨Z1105,Z4628,Z1105,Z1105⟩,⟨Z1876,Z5485,Z1876,Z1876⟩,⟨(R u49 Z2576 49),Z6350,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z386,Z3642,(R Z7368 u16 16),Z386⟩,⟨(R Z1305 u90 90),(R Z4831 u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2038,(R Z5658 u112 112),Z2038,Z2038⟩,⟨Z2776,Z6758,Z2776,Z2776⟩⟩,⟨⟨Z615,Z3859,(R Z7569 u88 88),Z615⟩,⟨(R u96 (R u84 Z1456 84) 96),(R Z4982 u90 90),(R u96 (R u84 Z1456 84) 96),(R u96 (R u84 Z1456 84) 96)⟩,⟨(R u43 Z2214 43),(R Z5794 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2916,(R Z6921 u16 16),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3252,(R Z7109 u88 88),(R u65 Z67 65)⟩,⟨Z956,(R (R Z4452 u90 90) u112 112),Z7739,Z956⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5303 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u64 Z2449 64),(R Z6054 u88 88),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u78 Z275 78),Z3496,Z7288,(R u78 Z275 78)⟩,⟨Z1131,(R Z4676 u112 112),Z1131,Z1131⟩,⟨(R u109 Z1925 109),Z5503,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2654 u20 20),(R Z6452 u88 88),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u65 Z440 65),Z3710,Z7413,(R u65 Z440 65)⟩,⟨Z1322,(R Z4871 u112 112),Z1322,Z1322⟩,⟨Z2059,Z5690,Z2059,Z2059⟩,⟨(R Z2812 u23 23),Z6809,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u78 Z699 78),Z3886,Z7599,(R u78 Z699 78)⟩,⟨Z1497,Z5008,Z1497,Z1497⟩,⟨(R u107 Z2236 107),Z5815,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2970,Z6939,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3317,(R Z7178 u16 16),(R u65 Z126 65)⟩,⟨(R u84 Z1029 84),(R Z4496 u112 112),Z7787,(R u84 Z1029 84)⟩,⟨Z1778,(R Z5439 u90 90),Z1778,Z1778⟩,⟨(R u113 Z2512 113),(R Z6236 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3555,(R (R Z7320 u16 16) u88 88),(R Z323 u23 23)⟩,⟨(R u87 Z1191 87),(R Z4721 u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1973,(R Z5607 u90 90),Z1973,Z1973⟩,⟨Z2681,Z6556,Z2681,Z2681⟩⟩,⟨⟨Z500,Z3760,Z7436,Z500⟩,⟨Z1377,Z4893,Z1377,Z1377⟩,⟨Z2082,(R Z5707 u126 126),Z2082,Z2082⟩,⟨(R u87 Z2833 87),Z6848,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 Z720 78),Z4078,(R Z7641 u88 88),(R u78 Z720 78)⟩,⟨Z1524,Z5043,Z1524,Z1524⟩,⟨(R u43 Z2252 43),Z5836,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3019 43),Z6969,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3099 u128 128),Z6997,(R u65 Z22 65)⟩,⟨Z808,(R Z4248 u126 126),(R Z7680 u88 88),Z808⟩,⟨(R u96 Z1601 96),Z5219,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u109 Z2316 109),Z5859,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3380,Z7223,(R u84 Z184 84)⟩,⟨(R u87 Z1083 87),Z4552,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1849,Z5463,Z1849,Z1849⟩,⟨(R u113 Z2549 113),Z6310,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z365,Z3602,(R Z7345 u16 16),Z365⟩,⟨Z1261,(R Z4800 u90 90),Z1261,Z1261⟩,⟨Z1997,(R (R Z5641 u90 90) u126 126),Z1997,Z1997⟩,⟨Z2753,(R Z6719 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R Z587 u16 16),Z3820,Z7497,(R Z587 u16 16)⟩,⟨Z1423,Z4954,Z1423,Z1423⟩,⟨Z2178,(R (R Z5745 u112 112) u126 126),Z2178,Z2178⟩,⟨(R u64 Z2860 64),Z6904,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3160 64),(R Z7053 u16 16),(R u1 Z39 1)⟩,⟨Z900,Z4368,Z7712,Z900⟩,⟨(R u96 Z1657 96),Z5265,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u45 Z2335 45),Z5988,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3439,Z7251,(R u65 Z232 65)⟩,⟨Z1109,(R Z4642 u126 126),Z1109,Z1109⟩,⟨Z1882,Z5491,Z1882,Z1882⟩,⟨(R u49 Z2591 49),(R Z6404 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z394,Z3654,(R Z7375 u16 16),Z394⟩,⟨Z1310,(R (R Z4836 u90 90) u126 126),Z1310,Z1310⟩,⟨Z2047,Z5662,Z2047,Z2047⟩,⟨Z2783,(R (R Z6767 u16 16) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u45 Z631 45),Z3864,(R Z7573 u88 88),(R u45 Z631 45)⟩,⟨Z1466,(R Z4988 u90 90),Z1466,Z1466⟩,⟨(R u43 Z2223 43),Z5801,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2930 113),(R Z6926 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3262 u128 128),Z7131,(R u65 Z71 65)⟩,⟨(R Z960 u20 20),(R Z4458 u90 90),Z7771,(R Z960 u20 20)⟩,⟨Z1744,Z5307,Z1744,Z1744⟩,⟨(R u49 Z2493 49),Z6068,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u78 Z287 78),Z3503,(R Z7297 u16 16),(R u78 Z287 78)⟩,⟨Z1141,Z4692,Z1141,Z1141⟩,⟨Z1939,Z5507,Z1939,Z1939⟩,⟨(R u84 Z2663 84),(R Z6459 u88 88),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z459,Z3716,Z7419,Z459⟩,⟨Z1326,Z4876,Z1326,Z1326⟩,⟨Z2063,Z5694,Z2063,Z2063⟩,⟨(R u87 Z2817 87),(R Z6819 u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u78 Z705 78),Z4004,Z7603,(R u78 Z705 78)⟩,⟨Z1501,Z5022,Z1501,Z1501⟩,⟨(R u107 Z2240 107),(R Z5823 u112 112),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2986,Z6944,Z2986,Z2986⟩⟩⟩,⟨⟨⟨Z148,Z3322,(R Z7186 u16 16),Z148⟩,⟨(R (R u84 Z1036 84) u88 88),Z4504,Z7792,(R (R u84 Z1036 84) u88 88)⟩,⟨Z1782,Z5443,Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R (R Z6248 u16 16) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3569,(R Z7325 u16 16),(R u87 Z332 87)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4726,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1981,(R (R Z5623 u90 90) u126 126),Z1981,Z1981⟩,⟨(R u49 Z2694 49),Z6576,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3765,Z7442,(R u43 Z519 43)⟩,⟨Z1385,(R Z4897 u112 112),Z1385,Z1385⟩,⟨Z2091,Z5724,Z2091,Z2091⟩,⟨(R u64 Z2842 64),Z6852,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z724,Z4108,(R Z7647 u88 88),Z724⟩,⟨(R (R Z1540 u14 14) u32 32),(R Z5047 u112 112),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨(R u107 Z2276 107),Z5842,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3035 107),(R Z6974 u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3052,(R Z6979 u88 88),(R u1 Z5 1)⟩,⟨Z750,(R Z4114 u126 126),(R Z7654 u88 88),Z750⟩,⟨(R u78 Z1553 78),(R Z5052 u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2298 45),(R Z5848 u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3328,Z7193,(R Z165 u20 20)⟩,⟨Z1042,Z4524,Z1042,Z1042⟩,⟨Z1807,Z5450,Z1807,Z1807⟩,⟨Z2522,(R Z6261 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u87 Z343 87),Z3578,(R (R Z7333 u16 16) u88 88),(R u87 Z343 87)⟩,⟨Z1217,Z4743,Z1217,Z1217⟩,⟨Z1986,(R Z5629 u90 90),Z1986,Z1986⟩,⟨(R u113 Z2718 113),Z6585,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3793,Z7453,(R u107 Z545 107)⟩,⟨Z1391,Z4902,Z1391,Z1391⟩,⟨(R Z2100 u112 112),Z5734,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2847,Z6869,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3104 u128 128),Z7004,(R u65 Z27 65)⟩,⟨(R u96 (R u78 Z817 78) 96),Z4338,Z7691,(R u96 (R u78 Z817 78) 96)⟩,⟨(R u96 (R u87 Z1606 87) 96),(R Z5243 u90 90),(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,⟨(R u109 Z2323 109),(R (R Z5864 u112 112) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z194,Z3412,(R Z7231 u88 88),Z194⟩,⟨Z1098,Z4612,Z1098,Z1098⟩,⟨Z1858,Z5477,Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z6316,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3620,(R Z7360 u16 16),(R Z377 u16 16)⟩,⟨Z1278,(R Z4808 u112 112),Z1278,Z1278⟩,⟨Z2017,(R (R Z5646 u90 90) u112 112),Z2017,Z2017⟩,⟨Z2759,(R Z6732 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z602,Z3835,Z7533,Z602⟩,⟨(R (R Z1439 u20 20) u32 32),(R Z4961 u112 112),(R (R Z1439 u20 20) u32 32),(R (R Z1439 u20 20) u32 32)⟩,⟨Z2202,(R Z5750 u126 126),Z2202,Z2202⟩,⟨(R (R Z2888 u88 88) u128 128),Z6910,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3174 64),(R Z7059 u16 16),(R u1 Z44 1)⟩,⟨(R Z907 u20 20),(R Z4436 u90 90),Z7721,(R Z907 u20 20)⟩,⟨(R (R u96 (R Z1675 u88 88) 96) u128 128),Z5286,(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (R u96 (R Z1675 u88 88) 96) u128 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6036,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z251,Z3465,Z7259,Z251⟩,⟨Z1114,Z4660,Z1114,Z1114⟩,⟨Z1888,Z5496,Z1888,Z1888⟩,⟨Z2628,Z6418,Z2628,Z2628⟩⟩,⟨⟨(R Z404 u88 88),Z3680,Z7398,(R Z404 u88 88)⟩,⟨Z1315,(R Z4847 u126 126),Z1315,Z1315⟩,⟨Z2052,(R Z5682 u112 112),Z2052,Z2052⟩,⟨Z2795,Z6784,Z2795,Z2795⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3875,Z7583,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1487,Z4998,Z1487,Z1487⟩,⟨(R u107 Z2228 107),(R Z5808 u112 112),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2953,Z6932,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u64 Z3269 64),Z7142,(R u1 Z101 1)⟩,⟨(R u84 Z970 84),(R (R Z4463 u90 90) u126 126),Z7778,(R u84 Z970 84)⟩,⟨Z1756,(R Z5312 u126 126),Z1756,Z1756⟩,⟨(R u49 Z2505 49),Z6176,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z296,Z3521,(R Z7302 u16 16),Z296⟩,⟨(R Z1147 u88 88),(R Z4698 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1959,(R Z5595 u90 90),Z1959,Z1959⟩,⟨(R u84 Z2669 84),Z6496,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R Z480 u14 14),Z3733,(R Z7426 u88 88),(R Z480 u14 14)⟩,⟨Z1333,Z4886,Z1333,Z1333⟩,⟨Z2068,(R (R Z5700 u112 112) u126 126),Z2068,Z2068⟩,⟨(R u87 Z2822 87),Z6832,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 Z713 78),Z4040,Z7628,(R u78 Z713 78)⟩,⟨Z1510,Z5032,Z1510,Z1510⟩,⟨(R u43 Z2245 43),(R Z5829 u112 112),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z6961,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3065 64),Z6984,(R u1 Z11 1)⟩,⟨Z772,Z4206,(R Z7658 u88 88),Z772⟩,⟨Z1585,(R Z5056 u126 126),Z1585,Z1585⟩,⟨(R u45 Z2308 45),(R Z5852 u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u84 Z173 84),Z3353,Z7206,(R u84 Z173 84)⟩,⟨(R Z1064 u23 23),Z4538,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u107 Z1828 107),Z5455,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2526 49),(R Z6288 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z353,Z3589,(R (R Z7337 u16 16) u88 88),Z353⟩,⟨(R (R Z1225 u23 23) u32 32),(R Z4749 u126 126),(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,⟨Z1990,(R Z5634 u90 90),Z1990,Z1990⟩,⟨(R u113 Z2726 113),Z6592,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3800,Z7457,(R u107 Z554 107)⟩,⟨Z1409,Z4929,Z1409,Z1409⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5738 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R Z6885 u16 16),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 Z3121 45),Z7012,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4354,Z7699,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1611,(R Z5253 u112 112),Z1611,Z1611⟩,⟨(R u109 Z2327 109),(R (R Z5868 u112 112) u126 126),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3418,Z7238,(R u1 Z207 1)⟩,⟨Z1102,Z4620,Z1102,Z1102⟩,⟨Z1866,Z5482,Z1866,Z1866⟩,⟨(R u113 Z2558 113),Z6336,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z381,Z3637,(R Z7365 u16 16),Z381⟩,⟨(R Z1301 u90 90),Z4812,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2025,(R (R Z5650 u90 90) u126 126),Z2025,Z2025⟩,⟨Z2770,(R Z6752 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z612,Z3849,Z7537,Z612⟩,⟨(R u84 Z1447 84),Z4965,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2206,(R Z5791 u112 112),Z2206,Z2206⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z6917 u16 16),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3216 64),Z7073,(R u65 Z64 65)⟩,⟨(R u84 Z925 84),(R (R Z4449 u90 90) u112 112),Z7735,(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5300,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6044,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z270,Z3491,Z7263,Z270⟩,⟨Z1128,(R Z4668 u126 126),Z1128,Z1128⟩,⟨(R u45 Z1904 45),(R Z5500 u112 112),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2651 u20 20),Z6434,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u1 Z423 1),Z3691,Z7409,(R u1 Z423 1)⟩,⟨Z1319,Z4858,Z1319,Z1319⟩,⟨Z2056,Z5686,Z2056,Z2056⟩,⟨(R Z2809 u23 23),Z6800,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u109 Z663 109),Z3881,Z7593,(R u109 Z663 109)⟩,⟨Z1492,Z5003,Z1492,Z1492⟩,⟨(R u107 Z2233 107),(R Z5812 u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2962,Z6936,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 Z3276 64),(R Z7175 u16 16),(R u65 Z117 65)⟩,⟨(R u84 Z1023 84),Z4472,Z7783,(R u84 Z1023 84)⟩,⟨Z1772,(R Z5435 u90 90),Z1772,Z1772⟩,⟨(R u113 Z2509 113),Z6212,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z309,Z3547,(R Z7307 u16 16),Z309⟩,⟨(R u87 Z1188 87),Z4712,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1967,(R Z5604 u90 90),Z1967,Z1967⟩,⟨(R u84 Z2673 84),Z6526,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u78 Z492 78),Z3756,(R Z7432 u88 88),(R u78 Z492 78)⟩,⟨Z1365,Z4890,Z1365,Z1365⟩,⟨Z2078,Z5704,Z2078,Z2078⟩,⟨Z2830,Z6836,Z2830,Z2830⟩⟩,⟨⟨(R u78 Z717 78),Z4048,(R Z7636 u88 88),(R u78 Z717 78)⟩,⟨Z1516,(R Z5040 u126 126),Z1516,Z1516⟩,⟨(R u43 Z2249 43),(R Z5833 u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3009 43),Z6965,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3076,Z6990,(R u65 Z19 65)⟩,⟨(R u78 Z804 78),Z4240,(R Z7674 u88 88),(R u78 Z804 78)⟩,⟨(R (R Z1596 u23 23) u32 32),Z5216,(R (R Z1596 u23 23) u32 32),(R (R Z1596 u23 23) u32 32)⟩,⟨(R u109 Z2313 109),(R Z5856 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z178,Z3373,Z7218,Z178⟩,⟨(R u87 Z1070 87),(R Z4546 u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1841,Z5460,Z1841,Z1841⟩,⟨(R u49 Z2530 49),(R Z6304 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z359,Z3598,(R (R Z7341 u16 16) u88 88),Z359⟩,⟨Z1255,Z4780,Z1255,Z1255⟩,⟨Z1994,(R (R Z5638 u90 90) u112 112),Z1994,Z1994⟩,⟨Z2748,Z6714,Z2748,Z2748⟩⟩,⟨⟨Z565,Z3816,Z7477,Z565⟩,⟨Z1413,(R Z4935 u126 126),Z1413,Z1413⟩,⟨Z2175,Z5742,Z2175,Z2175⟩,⟨(R u64 Z2857 64),Z6897,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3150 109),Z7043,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4362 u126 126),Z7706,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1618 87),Z5257,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2331 45),(R Z5872 u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3434,Z7246,(R u65 Z226 65)⟩,⟨Z1106,(R Z4632 u112 112),Z1106,Z1106⟩,⟨Z1877,(R Z5486 u126 126),Z1877,Z1877⟩,⟨(R u49 Z2578 49),Z6366,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z388,Z3649,(R Z7370 u16 16),Z388⟩,⟨Z1306,(R (R Z4833 u90 90) u112 112),Z1306,Z1306⟩,⟨Z2043,Z5659,Z2043,Z2043⟩,⟨Z2779,Z6760,Z2779,Z2779⟩⟩,⟨⟨Z616,Z3860,(R Z7570 u88 88),Z616⟩,⟨(R u96 (R u84 Z1457 84) 96),(R Z4985 u90 90),(R u96 (R u84 Z1457 84) 96),(R u96 (R u84 Z1457 84) 96)⟩,⟨(R u43 Z2216 43),Z5798,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2921 113),(R Z6922 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3258 u128 128),Z7119,(R u65 Z68 65)⟩,⟨(R (R Z957 u20 20) u23 23),(R Z4454 u90 90),Z7746,(R (R Z957 u20 20) u23 23)⟩,⟨Z1731,(R Z5304 u112 112),Z1731,Z1731⟩,⟨(R Z2457 u16 16),(R Z6056 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u78 Z281 78),Z3498,(R Z7294 u16 16),(R u78 Z281 78)⟩,⟨Z1138,Z4682,Z1138,Z1138⟩,⟨(R u109 Z1930 109),(R Z5504 u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2659,(R Z6456 u88 88),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z446 65),Z3712,Z7414,(R u65 Z446 65)⟩,⟨Z1323,Z4872,Z1323,Z1323⟩,⟨Z2060,(R Z5691 u126 126),Z2060,Z2060⟩,⟨(R Z2813 u23 23),Z6812,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u78 Z700 78),(R Z3997 u90 90),Z7600,(R u78 Z700 78)⟩,⟨Z1498,Z5009,Z1498,Z1498⟩,⟨(R u107 Z2237 107),(R Z5816 u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2971,Z6940,Z2971,Z2971⟩⟩⟩,⟨⟨⟨Z139,Z3318,(R Z7179 u16 16),Z139⟩,⟨(R u84 Z1030 84),Z4498,Z7788,(R u84 Z1030 84)⟩,⟨Z1779,(R Z5440 u90 90),Z1779,Z1779⟩,⟨(R u113 Z2513 113),(R Z6242 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z328,Z3557,(R Z7321 u16 16),Z328⟩,⟨(R u87 Z1192 87),(R Z4722 u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1975,(R (R Z5620 u90 90) u112 112),Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z6562,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z503 78),Z3762,Z7438,(R u78 Z503 78)⟩,⟨Z1378,(R Z4894 u112 112),Z1378,Z1378⟩,⟨Z2085,Z5721,Z2085,Z2085⟩,⟨Z2834,Z6849,Z2834,Z2834⟩⟩,⟨⟨(R u78 Z721 78),Z4080,(R Z7643 u88 88),(R u78 Z721 78)⟩,⟨Z1526,Z5044,Z1526,Z1526⟩,⟨(R u107 Z2270 107),(R Z5837 u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3028 107),(R Z6971 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3100 u128 128),Z6999,(R u65 Z23 65)⟩,⟨(R u96 Z809 96),Z4250,(R Z7682 u88 88),(R u96 Z809 96)⟩,⟨(R u96 Z1602 96),(R Z5220 u126 126),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u109 Z2317 109),(R Z5860 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z185,Z3382,Z7225,Z185⟩,⟨Z1093,Z4592,Z1093,Z1093⟩,⟨Z1850,Z5473,Z1850,Z1850⟩,⟨(R u113 Z2550 113),Z6312,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z366,Z3606,(R Z7349 u16 16),Z366⟩,⟨Z1266,Z4801,Z1266,Z1266⟩,⟨Z2000,(R Z5642 u90 90),Z2000,Z2000⟩,⟨Z2754,Z6720,Z2754,Z2754⟩⟩,⟨⟨(R Z588 u16 16),Z3821,(R Z7503 u88 88),(R Z588 u16 16)⟩,⟨Z1429,Z4955,Z1429,Z1429⟩,⟨Z2179,(R Z5746 u112 112),Z2179,Z2179⟩,⟨Z2867,(R Z6905 u88 88),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3162 64),(R Z7055 u16 16),(R u1 Z40 1)⟩,⟨Z901,(R Z4422 u90 90),Z7713,Z901⟩,⟨(R u96 Z1663 96),(R Z5266 u126 126),(R u96 Z1663 96),(R u96 Z1663 96)⟩,⟨(R u45 Z2337 45),Z5994,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3460,Z7252,(R u65 Z233 65)⟩,⟨Z1110,(R Z4644 u126 126),Z1110,Z1110⟩,⟨Z1884,(R Z5492 u126 126),Z1884,Z1884⟩,⟨(R u113 Z2602 113),Z6406,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z397,Z3672,(R Z7377 u16 16),Z397⟩,⟨Z1311,(R Z4837 u90 90),Z1311,Z1311⟩,⟨Z2048,(R Z5675 u112 112),Z2048,Z2048⟩,⟨(R Z2784 u126 126),(R Z6769 u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u45 Z633 45),Z3866,(R Z7574 u88 88),(R u45 Z633 45)⟩,⟨Z1467,(R (R Z4989 u90 90) u126 126),Z1467,Z1467⟩,⟨(R u43 Z2224 43),Z5804,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),(R Z6927 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z88,Z3263,Z7138,Z88⟩,⟨(R Z962 u23 23),(R Z4459 u90 90),Z7772,(R Z962 u23 23)⟩,⟨Z1748,(R Z5308 u126 126),Z1748,Z1748⟩,⟨(R u49 Z2495 49),(R Z6108 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u78 Z288 78),Z3505,(R Z7298 u16 16),(R u78 Z288 78)⟩,⟨(R Z1142 u88 88),(R Z4693 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,(R Z5508 u126 126),Z1943,Z1943⟩,⟨(R u84 Z2664 84),(R Z6460 u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z463,Z3718,Z7421,Z463⟩,⟨Z1327,(R Z4878 u112 112),Z1327,Z1327⟩,⟨Z2064,Z5695,Z2064,Z2064⟩,⟨Z2818,(R Z6820 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u78 Z708 78),Z4006,Z7608,(R u78 Z708 78)⟩,⟨Z1503,Z5023,Z1503,Z1503⟩,⟨(R u107 Z2241 107),Z5825,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2993 u126 126),Z6948,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨Z152,Z3323,Z7189,Z152⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4506 u126 126),Z7794,(R (R u84 Z1037 84) u88 88)⟩,⟨Z1784,Z5445,Z1784,Z1784⟩,⟨(R u113 Z2518 113),(R Z6252 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3570,(R Z7327 u16 16),(R u87 Z334 87)⟩,⟨(R (R u87 Z1196 87) u88 88),Z4728,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1982,(R Z5624 u90 90),Z1982,Z1982⟩,⟨(R u113 Z2708 113),Z6578,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3767,Z7444,(R u43 Z522 43)⟩,⟨Z1387,Z4898,Z1387,Z1387⟩,⟨Z2094,Z5726,Z2094,Z2094⟩,⟨Z2843,Z6853,Z2843,Z2843⟩⟩,⟨⟨(R Z746 u16 16),Z4109,(R Z7648 u88 88),(R Z746 u16 16)⟩,⟨(R Z1541 u32 32),(R Z5048 u112 112),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u107 Z2277 107),(R Z5843 u112 112),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3037 107),(R Z6975 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3057 64),(R Z6980 u88 88),(R u1 Z7 1)⟩,⟨Z755,(R Z4116 u126 126),(R Z7655 u88 88),Z755⟩,⟨(R u96 (R u78 Z1559 78) 96),Z5053,(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u45 Z2299 45),Z5849,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3339,Z7196,(R Z166 u20 20)⟩,⟨Z1051,Z4532,Z1051,Z1051⟩,⟨(R u107 Z1815 107),Z5451,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),(R Z6268 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3581,(R (R Z7334 u16 16) u88 88),(R u87 Z345 87)⟩,⟨(R (R (R Z1222 u20 20) u23 23) u32 32),(R Z4746 u112 112),(R (R (R Z1222 u20 20) u23 23) u32 32),(R (R (R Z1222 u20 20) u23 23) u32 32)⟩,⟨Z1987,(R (R Z5630 u90 90) u126 126),Z1987,Z1987⟩,⟨(R u113 Z2719 113),Z6586,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3794,Z7454,(R u107 Z547 107)⟩,⟨Z1397,(R Z4903 u126 126),Z1397,Z1397⟩,⟨(R Z2101 u112 112),Z5735,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u64 Z2848 64),Z6870,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3105,Z7005,(R u65 Z28 65)⟩,⟨(R u96 Z820 96),Z4344,Z7692,(R u96 Z820 96)⟩,⟨(R u96 (R u87 Z1607 87) 96),(R Z5244 u90 90),(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,⟨(R u109 Z2324 109),(R Z5865 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3413,(R Z7233 u88 88),(R u1 Z195 1)⟩,⟨Z1099,(R Z4614 u126 126),Z1099,Z1099⟩,⟨Z1859,Z5478,Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z6326,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3632,(R Z7362 u16 16),(R Z378 u16 16)⟩,⟨Z1279,Z4809,Z1279,Z1279⟩,⟨Z2018,(R Z5647 u90 90),Z2018,Z2018⟩,⟨Z2760,Z6739,Z2760,Z2760⟩⟩,⟨⟨Z603,Z3843,Z7534,Z603⟩,⟨(R u96 (R u84 Z1444 84) 96),Z4962,(R u96 (R u84 Z1444 84) 96),(R u96 (R u84 Z1444 84) 96)⟩,⟨Z2203,Z5751,Z2203,Z2203⟩,⟨(R Z2889 u88 88),Z6912,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3176,(R Z7064 u16 16),(R u1 Z45 1)⟩,⟨Z908,(R Z4440 u90 90),Z7723,Z908⟩,⟨(R (R u96 (R Z1676 u88 88) 96) u128 128),Z5288,(R (R u96 (R Z1676 u88 88) 96) u128 128),(R (R u96 (R Z1676 u88 88) 96) u128 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6038 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z263,Z3467,Z7260,Z263⟩,⟨Z1115,Z4662,Z1115,Z1115⟩,⟨Z1889,(R Z5497 u126 126),Z1889,Z1889⟩,⟨Z2636,Z6422,Z2636,Z2636⟩⟩,⟨⟨(R Z405 u88 88),Z3683,(R Z7399 u88 88),(R Z405 u88 88)⟩,⟨Z1316,Z4848,Z1316,Z1316⟩,⟨Z2053,Z5683,Z2053,Z2053⟩,⟨Z2801,Z6786,Z2801,Z2801⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3876,Z7584,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1488,Z4999,Z1488,Z1488⟩,⟨(R u107 Z2229 107),(R (R Z5809 u112 112) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2956,Z6933,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 Z3270 64),Z7143,(R u1 Z104 1)⟩,⟨(R u84 Z1017 84),(R (R Z4464 u90 90) u126 126),Z7779,(R u84 Z1017 84)⟩,⟨Z1768,(R Z5431 u90 90),Z1768,Z1768⟩,⟨(R u113 Z2506 113),Z6182,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,Z3525,(R Z7303 u16 16),Z300⟩,⟨(R u87 Z1185 87),(R Z4700 u112 112),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1962,(R (R Z5596 u90 90) u126 126),Z1962,Z1962⟩,⟨(R u84 Z2670 84),Z6500,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z484 u14 14),Z3735,(R Z7428 u88 88),(R Z484 u14 14)⟩,⟨Z1360,(R Z4887 u126 126),Z1360,Z1360⟩,⟨Z2069,(R Z5701 u112 112),Z2069,Z2069⟩,⟨(R u87 Z2823 87),Z6833,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4042 u126 126),(R Z7633 u88 88),(R u78 Z714 78)⟩,⟨Z1513,(R Z5034 u126 126),Z1513,Z1513⟩,⟨(R u43 Z2246 43),(R (R Z5830 u112 112) u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z2998 u90 90) u126 126),Z6962,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3067,Z6985,(R u1 Z12 1)⟩,⟨Z773,Z4208,(R Z7663 u88 88),Z773⟩,⟨Z1588,(R Z5209 u90 90),Z1588,Z1588⟩,⟨(R u45 Z2310 45),(R Z5853 u112 112),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3357,(R Z7215 u88 88),(R u84 Z175 84)⟩,⟨(R Z1065 u23 23),Z4540,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1833,Z5457,Z1833,Z1833⟩,⟨(R u49 Z2527 49),Z6298,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z354,Z3591,(R (R Z7338 u16 16) u88 88),Z354⟩,⟨(R (R (R Z1226 u20 20) u23 23) u32 32),Z4750,(R (R (R Z1226 u20 20) u23 23) u32 32),(R (R (R Z1226 u20 20) u23 23) u32 32)⟩,⟨Z1991,(R Z5635 u90 90),Z1991,Z1991⟩,⟨Z2731,Z6594,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z556 107),Z3810,Z7458,(R u107 Z556 107)⟩,⟨Z1410,Z4931,Z1410,Z1410⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5739,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,Z6890,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z3143 109),Z7014,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4356,Z7700,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1612 87),Z5254,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2328 109),(R Z5869 u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z211 1),Z3420,Z7239,(R u1 Z211 1)⟩,⟨Z1103,Z4624,Z1103,Z1103⟩,⟨Z1870,(R Z5483 u112 112),Z1870,Z1870⟩,⟨Z2574,Z6342,Z2574,Z2574⟩⟩,⟨⟨Z383,Z3639,(R Z7366 u16 16),Z383⟩,⟨(R Z1302 u90 90),(R Z4826 u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2026,(R Z5651 u90 90),Z2026,Z2026⟩,⟨Z2772,Z6753,Z2772,Z2772⟩⟩,⟨⟨Z613,Z3854,(R Z7567 u88 88),Z613⟩,⟨(R u84 Z1448 84),(R Z4979 u90 90),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u43 Z2211 43),Z5792,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2893,(R Z6919 u16 16),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 Z3220 64),Z7086,(R u65 Z65 65)⟩,⟨(R Z934 u90 90),(R (R Z4450 u90 90) u112 112),Z7737,(R Z934 u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5301 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6050,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z272 u14 14),Z3493,Z7274,(R Z272 u14 14)⟩,⟨Z1129,Z4672,Z1129,Z1129⟩,⟨(R u109 Z1918 109),(R (R Z5501 u112 112) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2652 u20 20),Z6438,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u65 Z434 65),Z3707,(R Z7411 u88 88),(R u65 Z434 65)⟩,⟨Z1320,Z4868,Z1320,Z1320⟩,⟨Z2057,(R Z5688 u112 112),Z2057,Z2057⟩,⟨(R Z2810 u23 23),(R Z6806 u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u109 Z664 109),Z3883,Z7595,(R u109 Z664 109)⟩,⟨Z1493,Z5006,Z1493,Z1493⟩,⟨(R u107 Z2234 107),Z5813,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2965,Z6937,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 Z3278 64),(R (R Z7176 u16 16) u88 88),(R u65 Z118 65)⟩,⟨(R u84 Z1024 84),Z4480,Z7784,(R u84 Z1024 84)⟩,⟨Z1774,(R Z5436 u90 90),Z1774,Z1774⟩,⟨(R u113 Z2510 113),Z6216,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z315,Z3551,(R (R Z7308 u16 16) u88 88),Z315⟩,⟨(R u87 Z1189 87),(R Z4716 u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1969,(R Z5605 u90 90),Z1969,Z1969⟩,⟨(R u84 Z2674 84),Z6528,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u78 Z496 78),Z3758,Z7434,(R u78 Z496 78)⟩,⟨Z1366,Z4891,Z1366,Z1366⟩,⟨Z2079,(R Z5705 u126 126),Z2079,Z2079⟩,⟨(R u87 Z2831 87),Z6839,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u78 Z718 78),Z4062,(R Z7638 u88 88),(R u78 Z718 78)⟩,⟨Z1517,Z5041,Z1517,Z1517⟩,⟨(R u43 Z2250 43),Z5834,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3015 43),Z6967,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3080,Z6992,(R u65 Z20 65)⟩,⟨(R u78 Z805 78),Z4244,(R Z7678 u88 88),(R u78 Z805 78)⟩,⟨(R u96 Z1599 96),(R Z5217 u112 112),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u109 Z2314 109),Z5857,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3375,Z7220,(R u84 Z179 84)⟩,⟨(R u87 Z1072 87),(R Z4548 u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1844,Z5461,Z1844,Z1844⟩,⟨(R u49 Z2531 49),Z6306,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z360,Z3599,(R Z7343 u16 16),Z360⟩,⟨Z1258,(R Z4782 u126 126),Z1258,Z1258⟩,⟨Z1995,(R Z5639 u90 90),Z1995,Z1995⟩,⟨Z2749,(R Z6715 u16 16),Z2749,Z2749⟩⟩,⟨⟨Z579,Z3817,Z7484,Z579⟩,⟨Z1416,Z4936,Z1416,Z1416⟩,⟨Z2176,(R Z5743 u112 112),Z2176,Z2176⟩,⟨(R u64 Z2858 64),(R Z6901 u16 16),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 Z3151 109),Z7044,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4364 u126 126),Z7708,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1652 96),(R Z5263 u112 112),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u45 Z2332 45),Z5964,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3436,Z7248,(R u65 Z227 65)⟩,⟨Z1107,Z4636,Z1107,Z1107⟩,⟨Z1879,(R Z5489 u112 112),Z1879,Z1879⟩,⟨(R u49 Z2579 49),Z6368,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z390,Z3651,(R Z7372 u16 16),Z390⟩,⟨Z1308,(R Z4834 u90 90),Z1308,Z1308⟩,⟨Z2044,Z5660,Z2044,Z2044⟩,⟨(R Z2781 u126 126),(R Z6764 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z617,Z3861,(R Z7571 u88 88),Z617⟩,⟨(R u96 Z1458 96),(R (R Z4986 u90 90) u112 112),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u43 Z2218 43),Z5799,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2924 113),(R Z6923 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3260 u128 128),Z7123,(R u65 Z69 65)⟩,⟨(R (R Z958 u20 20) u23 23),(R Z4456 u90 90),Z7757,(R (R Z958 u20 20) u23 23)⟩,⟨Z1742,(R (R Z5305 u112 112) u126 126),Z1742,Z1742⟩,⟨(R u49 Z2490 49),Z6064,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3500,(R (R Z7295 u16 16) u88 88),(R u78 Z282 78)⟩,⟨Z1139,Z4684,Z1139,Z1139⟩,⟨(R u109 Z1931 109),Z5505,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u84 Z2661 84),(R Z6457 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z449 65),Z3713,Z7415,(R u65 Z449 65)⟩,⟨Z1324,(R Z4874 u126 126),Z1324,Z1324⟩,⟨Z2061,Z5692,Z2061,Z2061⟩,⟨Z2815,Z6814,Z2815,Z2815⟩⟩,⟨⟨(R u78 Z702 78),(R Z3998 u90 90),Z7601,(R u78 Z702 78)⟩,⟨Z1499,(R Z5010 u126 126),Z1499,Z1499⟩,⟨(R u107 Z2238 107),Z5819,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2972,Z6941,Z2972,Z2972⟩⟩⟩,⟨⟨⟨Z141,Z3319,(R Z7180 u16 16),Z141⟩,⟨(R u84 Z1031 84),Z4500,Z7789,(R u84 Z1031 84)⟩,⟨Z1780,(R (R Z5441 u90 90) u126 126),Z1780,Z1780⟩,⟨(R u113 Z2515 113),(R Z6244 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3564,(R Z7322 u16 16),(R u87 Z329 87)⟩,⟨(R u87 Z1193 87),(R Z4723 u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1976,(R Z5621 u90 90),Z1976,Z1976⟩,⟨(R u49 Z2687 49),Z6564,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z509 u90 90),Z3763,Z7439,(R Z509 u90 90)⟩,⟨Z1381,(R Z4895 u112 112),Z1381,Z1381⟩,⟨Z2087,Z5722,Z2087,Z2087⟩,⟨Z2840,Z6850,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z722 78),(R Z4102 u112 112),(R Z7644 u88 88),(R u78 Z722 78)⟩,⟨Z1528,(R Z5045 u126 126),Z1528,Z1528⟩,⟨(R u107 Z2271 107),Z5840,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3031 107),(R Z6972 u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3101 u128 128),Z7001,(R u65 Z24 65)⟩,⟨(R u96 Z811 96),Z4252,(R Z7683 u88 88),(R u96 Z811 96)⟩,⟨(R u96 (R u87 Z1603 87) 96),Z5221,(R u96 (R u87 Z1603 87) 96),(R u96 (R u87 Z1603 87) 96)⟩,⟨(R u109 Z2319 109),Z5861,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3392,(R Z7227 u88 88),(R u84 Z186 84)⟩,⟨Z1095,Z4596,Z1095,Z1095⟩,⟨Z1852,Z5474,Z1852,Z1852⟩,⟨(R u113 Z2551 113),Z6313,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z369,Z3608,(R Z7351 u16 16),Z369⟩,⟨Z1267,Z4802,Z1267,Z1267⟩,⟨Z2006,(R (R Z5643 u90 90) u112 112),Z2006,Z2006⟩,⟨Z2755,Z6722,Z2755,Z2755⟩⟩,⟨⟨Z589,Z3823,(R Z7510 u88 88),Z589⟩,⟨(R (R Z1434 u20 20) u32 32),Z4957,(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨Z2195,Z5747,Z2195,Z2195⟩,⟨Z2869,Z6906,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3169 64),(R (R Z7056 u16 16) u88 88),(R u1 Z41 1)⟩,⟨(R Z904 u20 20),(R Z4424 u90 90),Z7714,(R Z904 u20 20)⟩,⟨(R u96 (R Z1672 u88 88) 96),Z5267,(R u96 (R Z1672 u88 88) 96),(R u96 (R Z1672 u88 88) 96)⟩,⟨(R u109 Z2360 109),Z5996,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3462,Z7253,(R u65 Z237 65)⟩,⟨Z1111,Z4648,Z1111,Z1111⟩,⟨Z1885,Z5493,Z1885,Z1885⟩,⟨(R u113 Z2605 113),Z6410,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3674,(R Z7379 u16 16),(R Z400 u88 88)⟩,⟨Z1312,Z4841,Z1312,Z1312⟩,⟨Z2049,Z5676,Z2049,Z2049⟩,⟨(R Z2785 u126 126),(R Z6770 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u45 Z634 45),Z3868,(R Z7576 u88 88),(R u45 Z634 45)⟩,⟨Z1468,(R Z4990 u90 90),Z1468,Z1468⟩,⟨(R u43 Z2225 43),(R Z5805 u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2937 113),(R Z6928 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 Z3265 64),Z7139,(R u1 Z89 1)⟩,⟨(R u87 (R u84 Z967 84) 87),(R Z4460 u90 90),Z7774,(R u87 (R u84 Z967 84) 87)⟩,⟨Z1753,Z5309,Z1753,Z1753⟩,⟨(R u49 Z2496 49),Z6118,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3506,(R Z7299 u16 16),(R u78 Z290 78)⟩,⟨(R Z1143 u88 88),(R Z4694 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1949,(R Z5587 u90 90),Z1949,Z1949⟩,⟨Z2666,(R Z6478 u88 88),Z2666,Z2666⟩⟩,⟨⟨Z469,Z3719,(R Z7423 u88 88),Z469⟩,⟨Z1329,Z4879,Z1329,Z1329⟩,⟨Z2065,(R Z5696 u126 126),Z2065,Z2065⟩,⟨Z2819,(R Z6823 u88 88),Z2819,Z2819⟩⟩,⟨⟨(R u78 Z709 78),Z4008,Z7614,(R u78 Z709 78)⟩,⟨Z1506,(R Z5027 u126 126),Z1506,Z1506⟩,⟨Z2242,(R Z5826 u126 126),Z2242,Z2242⟩,⟨(R (R Z2994 u90 90) u126 126),Z6950,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨Z159,Z3325,(R Z7190 u88 88),Z159⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4508 u126 126),Z7813,(R (R u84 Z1038 84) u88 88)⟩,⟨(R u43 Z1789 43),Z5447,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),(R Z6256 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3572,(R Z7328 u16 16),(R u87 Z336 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z4730 u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z1983,(R Z5626 u90 90),Z1983,Z1983⟩,⟨(R u113 Z2712 113),Z6580,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3769,Z7447,(R u43 Z531 43)⟩,⟨Z1388,(R Z4899 u126 126),Z1388,Z1388⟩,⟨(R Z2097 u112 112),(R Z5727 u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2844,Z6854,Z2844,Z2844⟩⟩,⟨⟨(R Z747 u16 16),Z4110,(R Z7650 u88 88),(R Z747 u16 16)⟩,⟨(R (R Z1543 u14 14) u32 32),(R (R Z5049 u112 112) u126 126),(R (R Z1543 u14 14) u32 32),(R (R Z1543 u14 14) u32 32)⟩,⟨(R u107 Z2278 107),(R (R Z5845 u112 112) u126 126),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3042 107),(R Z6976 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40236 ok40236)
