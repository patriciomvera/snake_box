import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s35556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 9371720687753653223440) (lf 1466531) (lf 1466531)) (node (lf 9224227823600260169882) (lf 950352989393338382) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1663131) (lf 8560036937906308562980) (lf 1663131) (lf 1663131))) (node (node (lf 40134926082057) (lf 3391803) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884532267570048622626) (lf 9371900836136794882072) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 4362592313) (lf 666607515399782408) (lf 4362592313) (lf 4362592313)) (node (lf 16040911047) (lf 1099008062591500326) (lf 16040911047) (lf 16040911047))) (node (node (lf 113809185431687) (lf 3195253) (lf 113809185431687) (lf 113809185431687)) (node (lf 11745468585) (lf 139650460008506) (lf 11745468585) (lf 11745468585)) (node (lf 128107668906121) (lf 8559928838321111941132) (lf 128107668906121) (lf 128107668906121)) (node (lf 202317522337872) (lf 140753327095864) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 954862087250813060) (lf 13826023502) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1499191) (lf 9371765736944066543656) (lf 1499191) (lf 1499191)) (node (lf 12544308436063486623764) (lf 1062939681542668302) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1153058410315186392))) (node (node (node (lf 1204363) (lf 3195157) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 9150512881256066826256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356211743) (lf 950363986388828202) (lf 35738356211743) (lf 35738356211743)) (node (lf 876645) (lf 936838887815708708) (lf 876645) (lf 876645))) (node (node (lf 110512261177481) (lf 3195205) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538124898341) (lf 98967321215016) (lf 33538124898341) (lf 33538124898341)) (node (lf 6778593349) (lf 747672308692598792) (lf 6778593349) (lf 6778593349)) (node (lf 1117020816129425608) (lf 1062953977073090602) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7600842271574514024582) (lf 3506557) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 32439284441139) (lf 6420223629252828135454) (lf 32439284441139) (lf 32439284441139)) (node (lf 182524299526212) (lf 9445471633052583362572) (lf 182524299526212) (lf 182524299526212)) (node (lf 112434528969722038816768052) (lf 1098992666072973372) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1677893641) (lf 900827140072210486) (lf 1677893641) (lf 1677893641)) (node (lf 1107989974220161190) (lf 7084369475098456277038) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 974919) (lf 1098956382189060110) (lf 974919) (lf 974919)) (lf 1711438235333197884))) (node (node (node (lf 4630814725) (lf 3260709) (lf 4630814725) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 7084261376612771282968) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 96114251527134608856891438) (lf 104459175182396) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1925315) (lf 9445669804630327558180) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3539279) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 6912860231) (lf 882780298319167496) (lf 6912860231) (lf 6912860231)) (node (lf 9224444023324234301610) (lf 1098976173398392882) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697059465) (lf 1144021517400522768) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929043885775664726162) (lf 6715425577628246376478) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071971074416656582) (lf 1071933684510556172) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8121147447) (lf 9445831948510564352062) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671579275) (lf 6198790635077291409424) (lf 10671579275) (lf 10671579275)) (node (lf 35737953542169) (lf 9372062981116543303732) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385289) (lf 9445831922122285285390) (lf 5973385289) (lf 5973385289)) (lf 140204310388927))) (node (node (node (lf 4765048839) (lf 3359023) (lf 4765048839) (lf 4765048839)) (node (lf 10920940896786378440712) (lf 7084360455804573614104) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 140200551866543) (lf 6051162634893771505672) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638241445) (lf 1098969576328593446) (lf 15638241445) (lf 15638241445))) (node (node (lf 94567664820362) (lf 3195235) (lf 94567664820362) (lf 94567664820362)) (node (lf 11745452175) (lf 113261777895476) (lf 11745452175) (lf 11745452175)) (node (lf 99135754527523827993837576) (lf 8781505937789120135176) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 140203773485231) (lf 129755123269688) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46730922074131) (lf 13087653934) (lf 46730922074131) (lf 46730922074131)) (node (lf 64325524332597) (lf 9372062969021915398174) (lf 64325524332597) (lf 64325524332597)) (node (lf 14027448521) (lf 8560226075896518934540) (lf 14027448521) (lf 14027448521)) (node (lf 66528306077753) (lf 1153052362329292910) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 855771350710796430) (lf 136349106503696) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 33539064487979) (lf 9371900865823608832078) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007711) (lf 129752304648212) (lf 1007711) (lf 1007711)) (lf 8658034753)))) (node (node (node (node (lf 155655) (lf 3293449) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 9150368766067990708240) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094124085) (lf 950373880517230612) (lf 4094124085) (lf 4094124085)) (node (lf 778319) (lf 8560054952304818077732) (lf 778319) (lf 778319))) (node (node (lf 84122371432583) (lf 3277117) (lf 84122371432583) (lf 84122371432583)) (node (lf 102816082665643) (lf 95668115193886) (lf 102816082665643) (lf 102816082665643)) (node (lf 8657575997) (lf 6125057697579801018376) (lf 8657575997) (lf 8657575997)) (node (lf 9076870068535266164902) (lf 1062947380003225642) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911371) (lf 3424633) (lf 96217938911371) (lf 96217938911371)) (node (lf 11745435793) (lf 136352327729216) (lf 11745435793) (lf 11745435793)) (node (lf 8560262138234951729288) (lf 666609714691473420) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852679219) (lf 1044939574134423612) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691241495) (lf 16644595832) (lf 3691241495) (lf 3691241495)) (node (lf 34638307680295) (lf 9150449844055423057960) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 1062940781054312462) (lf 134704470204565) (lf 134704470204565)) (lf 1007731))) (node (node (node (lf 1597587) (lf 3408159) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 95667712540696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823350956063) (lf 129756533440554) (lf 69823350956063) (lf 69823350956063)) (node (lf 942187) (lf 1098968476816965668) (lf 942187) (lf 942187))) (node (node (lf 7379454313395251101828) (lf 3424585) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1351104630041640972) (lf 109962437656616) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 125908377215173) (lf 1062940780651659272) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117020815994978472) (lf 1062977066817617962) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 44531361898509) (lf 3408255) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031319406406334308386) (lf 7379454321087469649950) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 61028331806735) (lf 8781397853597086302220) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905641205973) (lf 1153049056546455612) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 84122774184073) (lf 1144021520219095098) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 9371810776238875213870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777875) (lf 7674701296663068655630) (lf 1777875) (lf 1777875)) (lf 2089087))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 6862945483724127797272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691405471) (lf 15839420476) (lf 106115691405471) (lf 106115691405471)) (node (lf 1597603) (lf 1071986464693010468) (lf 1597603) (lf 1597603))) (node (node (lf 11476885643) (lf 3473749) (lf 11476885643) (lf 11476885643)) (node (lf 34637770743823) (lf 100067235512366) (lf 34637770743823) (lf 34637770743823)) (node (lf 15503794375) (lf 1071931485487300616) (lf 15503794375) (lf 15503794375)) (node (lf 15906717868) (lf 1153051258925350962) (lf 15906717868) (lf 15906717868))) (node (node (lf 14026940557) (lf 13087473688) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286643) (lf 7084369466302363254814) (lf 33538930286643) (lf 33538930286643)) (node (lf 1071970524325265550) (lf 882782497342455820) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114800375) (lf 1071986466840494148) (lf 17114800375) (lf 17114800375))) (node (node (lf 837756402512576650) (lf 9371630615761105649680) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 66524279119897) (lf 9150449851752004452406) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973286937) (lf 1062939681945321492) (lf 5973286937) (lf 5973286937)) (lf 1153061708850118846))) (node (node (node (lf 13355786375) (lf 3195187) (lf 13355786375) (lf 13355786375)) (node (lf 11342766217) (lf 7379517368183718068248) (lf 11342766217) (lf 11342766217)) (node (lf 140200551833759) (lf 7010393326728413020168) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443547845) (lf 129753512640550) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603766799) (lf 3178857) (lf 25840603766799) (lf 25840603766799)) (node (lf 16040452263) (lf 102266795671606) (lf 16040452263) (lf 16040452263)) (node (lf 128106595147973) (lf 8781587002582412951560) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712696983758) (lf 1044942872669356088) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10182981059645284720644) (lf 13087719478) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538661720085) (lf 7084333443002902364200) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912791167120) (lf 9003056020057410568204) (lf 114912791167120) (lf 114912791167120)) (lf 113643749955258445950812216)) (node (node (lf 4362280977) (lf 6715326490739862650896) (lf 4362280977) (lf 4362280977)) (node (lf 94905178124558541550600218) (lf 950363984107126792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007691) (lf 936830091722719252) (lf 1007691) (lf 1007691)) (lf 17249018049)))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 9371756716550672252944) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074925) (lf 116009483042852) (lf 4094074925) (lf 4094074925)) (node (lf 17248788689) (lf 801730897652367396) (lf 17248788689) (lf 17248788689))) (node (node (lf 84122371432581) (lf 3350935) (lf 84122371432581) (lf 84122371432581)) (node (lf 102816082649227) (lf 105563719991326) (lf 102816082649227) (lf 102816082649227)) (node (lf 17181450430) (lf 738665109706276872) (lf 17181450430) (lf 17181450430)) (node (lf 8121032745) (lf 882798990016839722) (lf 8121032745) (lf 8121032745))) (node (node (lf 113810124955783) (lf 3539321) (lf 113810124955783) (lf 113810124955783)) (node (lf 12953428113) (lf 136352864600136) (lf 12953428113) (lf 12953428113)) (node (lf 647243) (lf 1062930885315297292) (lf 647243) (lf 647243)) (node (lf 9224480056519836713138) (lf 1153025966801928252) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282175639) (lf 1116999920575774750) (lf 12282175639) (lf 12282175639)) (node (lf 93696104703966975552176150) (lf 9371873823335123632168) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9002984002601856041108) (lf 8560054940210190172174) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114816755))) (node (node (node (lf 1409359877) (lf 3178785) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952419553314) (lf 105563317338136) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638576082975) (lf 116010422599730) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990885) (lf 1044925280483246116) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3440973) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 139649252048936) (lf 95119232770189) (lf 95119232770189)) (node (lf 954873085387358340) (lf 765686707470549000) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16846266603) (lf 1153051258388480042) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140957193) (lf 3539327) (lf 1140957193) (lf 1140957193)) (node (lf 100617462112403) (lf 9371702681051725103134) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644900102929432590) (lf 1062942979943383052) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117027414004498644) (lf 1153055653616320572) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 118757524684948) (lf 1116999922857476160) (lf 118757524684948) (lf 118757524684948)) (node (lf 66524279136309) (lf 9371900848231422787630) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728711) (lf 8560226076996030562318) (lf 1728711) (lf 1728711)) (lf 115457138711704186097745982))) (node (node (node (lf 11074183301) (lf 3457321) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 7822176175558769311768) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200686117047) (lf 1044939574134595646) (lf 140200686117047) (lf 140200686117047)) (node (lf 7047258181) (lf 1062942981688213542) (lf 7047258181) (lf 7047258181))) (node (node (lf 1140957195) (lf 3424599) (lf 1140957195) (lf 1140957195)) (node (lf 61027123585063) (lf 113261375242286) (lf 61027123585063) (lf 61027123585063)) (node (lf 8486430125394151096454) (lf 936823494652952584) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960527) (lf 127550328635448) (lf 7449960527) (lf 7449960527))) (node (node (lf 3422724115) (lf 1144021517937393688) (lf 3422724115) (lf 3422724115)) (node (lf 33538661834789) (lf 7600896314765679738910) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465169) (lf 1098955282677465100) (lf 5436465169) (lf 5436465169)) (node (lf 16577880247) (lf 9445777915210640457808) (lf 16577880247) (lf 16577880247))) (node (node (lf 86441664369572064459407374) (lf 95667175669776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524279021593) (lf 7600923351756606799930) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885013) (lf 765693304271880212) (lf 16711885013) (lf 16711885013)) (lf 1056895))) (node (node (node (lf 11208417415) (lf 3408183) (lf 11208417415) (lf 11208417415)) (node (lf 15637749925) (lf 9150422813661565763608) (lf 15637749925) (lf 15637749925)) (node (lf 9371810785588751548574) (lf 9445363544462503018504) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7047274535) (lf 1062953976804655142) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789794823) (lf 3342697) (lf 43432789794823) (lf 43432789794823)) (node (lf 105015105904807) (lf 116560447045686) (lf 105015105904807) (lf 105015105904807)) (node (lf 119311039013061) (lf 8781695088973470040072) (lf 119311039013061) (lf 119311039013061)) (node (lf 1144045712428351662) (lf 129756331376696) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 99516071190661) (lf 12886237248) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 7084360464600666636328) (lf 99517816152213) (lf 99517816152213)) (node (lf 1745107) (lf 1153051256375214092) (lf 1745107) (lf 1745107)) (lf 141303956300021)) (node (node (lf 158333969563664) (lf 6641584550441164013584) (lf 158333969563664) (lf 158333969563664)) (node (lf 138001528610987) (lf 950340894631034892) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810643) (lf 8781505944386189901844) (lf 1810643) (lf 1810643)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 3211535) (lf 1138823) (lf 1138823)) (node (lf 125905424130181) (lf 9150449830861283524624) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738356244527) (lf 129756533407782) (lf 35738356244527) (lf 35738356244527)) (node (lf 17181671640) (lf 9445534696641506197540) (lf 17181671640) (lf 17181671640))) (node (node (lf 110511187370117) (lf 3473729) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 136350046027806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630403) (lf 1062939681140015112) (lf 1630403) (lf 1630403)) (node (lf 136904835915945) (lf 1071950177184972842) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7600770206283894702214) (lf 3391869) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105564794618000) (lf 139651802185806) (lf 105564794618000) (lf 105564794618000)) (node (lf 13893197963) (lf 738667308729532428) (lf 13893197963) (lf 13893197963)) (node (lf 8121131061) (lf 1098986069003108412) (lf 8121131061) (lf 8121131061))) (node (node (lf 12282224791) (lf 878307492130979886) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322675) (lf 9150539918246993887276) (lf 135802505322675) (lf 135802505322675)) (node (lf 974937) (lf 855761998687174670) (lf 974937) (lf 974937)) (lf 16846250171))) (node (node (node (lf 2483134469) (lf 3293473) (lf 2483134469) (lf 2483134469)) (node (lf 100617059377319) (lf 136349643374616) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216672815) (lf 116012436029496) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990887) (lf 1153011673150750756) (lf 1990887) (lf 1990887))) (node (node (lf 80396297311661228071944203) (lf 3408207) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15906218149) (lf 102266124582956) (lf 15906218149) (lf 15906218149)) (node (lf 1630279) (lf 801715504221143048) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 1098976173398360114) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724190736521) (lf 9664225296) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816619585683) (lf 6862972508620426952734) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405666967695) (lf 8781451896792614846476) (lf 131405666967695) (lf 131405666967695)) (node (lf 1103514964915290292) (lf 1062977068159795262) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269787) (lf 1144024269602144328) (lf 1269787) (lf 1269787)) (node (lf 31339772715033) (lf 7600923348458071916596) (lf 31339772715033) (lf 31339772715033)) (node (lf 1630359) (lf 1071986463216615438) (lf 1630359) (lf 1630359)) (lf 141304358985919))) (node (node (node (lf 1105927) (lf 3260715) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 9150368770466037219352) (lf 31338833158153) (lf 31338833158153)) (node (lf 105015911309487) (lf 129757943062632) (lf 105015911309487) (lf 105015911309487)) (node (lf 6778560549) (lf 936839987327336486) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 3490139) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328850567594852366) (lf 100067638165556) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729796874249) (lf 1152996279987961864) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523735087) (lf 140746078781496) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 13087604776) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 9371810767442782191646) (lf 64324987412517) (lf 64324987412517)) (node (lf 663625) (lf 1062953975059824652) (lf 663625) (lf 663625)) (node (lf 9372063017957968363702) (lf 1099008067020685416) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 87421510402190) (lf 105562780467216) (lf 87421510402190) (lf 87421510402190)) (node (lf 94300641436780481642561560) (lf 9150485886046581620800) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1777817) (lf 1062947378526830612) (lf 1777817) (lf 1777817)) (lf 8658083905))) (node (node (node (lf 22541129293829) (lf 3178809) (lf 22541129293829) (lf 22541129293829)) (node (lf 1400875) (lf 9371810764144247308312) (lf 1400875) (lf 1400875)) (node (lf 1581121) (lf 7010402333927667777544) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 1062977066549182502) (lf 16577798375) (lf 16577798375))) (node (node (lf 81605370723245044522893318) (lf 3441009) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403384971407) (lf 109963645616186) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595131529) (lf 1153051256106778632) (lf 128106595131529) (lf 128106595131529)) (node (lf 8657952849) (lf 129757942186040) (lf 8657952849) (lf 8657952849))) (node (node (lf 810731505810817156) (lf 13423108168) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517749035156) (lf 6863008542915004121128) (lf 99517749035156) (lf 99517749035156)) (node (lf 1744981) (lf 738668407972724750) (lf 1744981) (lf 1744981)) (lf 9445854497302812360920)) (node (node (lf 417827) (lf 7822176171160722800656) (lf 417827) (lf 417827)) (node (lf 1126004372998078634) (lf 950363984375562252) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728715) (lf 6272640672762163413028) (lf 1728715) (lf 1728715)) (lf 3293443))))) (node (node (node (node (node (lf 90117) (lf 3211529) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 6715398548333900709904) (lf 1351717) (lf 1351717)) (node (lf 35738222026805) (lf 950352989795991572) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056347) (lf 1062940782530707492) (lf 2056347) (lf 2056347))) (node (node (lf 79790579942186610048679940) (lf 3522875) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 9372062965723380514840) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 70922862583865) (lf 666607515668217864) (lf 70922862583865) (lf 70922862583865)) (node (lf 16040911015) (lf 1153051258120044582) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938927759) (lf 3252619) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953444525) (lf 109964048269376) (lf 12953444525) (lf 12953444525)) (node (lf 8560262142083443769540) (lf 1062927586780364812) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 202318730346576) (lf 1153055653616320568) (lf 202318730346576) (lf 202318730346576))) (node (node (lf 1237015) (lf 14228414548) (lf 1237015) (lf 1237015)) (node (lf 34638441930803) (lf 9371783751342576058408) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704738771141) (lf 9445471634152094990350) (lf 134704738771141) (lf 134704738771141)) (lf 1153058410180968664))) (node (node (node (lf 1335435) (lf 3227925) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 86871619387416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 69823350956087) (lf 950367284923760682) (lf 69823350956087) (lf 69823350956087)) (node (lf 942181) (lf 1044925280483213348) (lf 942181) (lf 942181))) (node (node (lf 110512261243017) (lf 3211591) (lf 110512261243017) (lf 110512261243017)) (node (lf 24741897609229) (lf 100066832859176) (lf 24741897609229) (lf 24741897609229)) (node (lf 6778691653) (lf 747672308961034248) (lf 6778691653) (lf 6778691653)) (node (lf 1117020816129425576) (lf 9445588743135569625130) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1187857) (lf 3539325) (lf 1187857) (lf 1187857)) (node (lf 30240126951443) (lf 6715371534432717832222) (lf 30240126951443) (lf 30240126951443)) (node (lf 182524299526156) (lf 747674507715854348) (lf 182524299526156) (lf 182524299526156)) (node (lf 136905641320661) (lf 1153035862406725692) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3825410069) (lf 954870335600754742) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974220161174) (lf 9371765740242601426990) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 581655) (lf 1152999578522812430) (lf 581655) (lf 581655)) (lf 208915800211516))) (node (node (node (lf 9463472261) (lf 3309861) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 9371657641756916432920) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 96114251527134608588390430) (lf 116011227922492) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1925283) (lf 1062977066414964772) (lf 1925283) (lf 1925283))) (node (node (lf 10403045515) (lf 3375445) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743847) (lf 136350985551916) (lf 34637770743847) (lf 34637770743847)) (node (lf 5302181895) (lf 936823494652919816) (lf 5302181895) (lf 5302181895)) (node (lf 15906717924) (lf 1153019369732145202) (lf 15906717924) (lf 15906717924))) (node (node (lf 14026940559) (lf 10200834072) (lf 14026940559) (lf 14026940559)) (node (lf 8929061900174174208146) (lf 7379508364282998194206) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 936862535504150670) (lf 1098955282677432332) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523800691) (lf 8560226106682844512324) (lf 8523800691) (lf 8523800691))) (node (node (lf 12550660251) (lf 6715299469142098378768) (lf 12550660251) (lf 12550660251)) (node (lf 66524816023605) (lf 7084387493895012302902) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901717) (lf 6567779561946705330196) (lf 8120901717) (lf 8120901717)) (lf 1153061709118619886))) (node (node (node (lf 9597689991) (lf 3457327) (lf 9597689991) (lf 9597689991)) (node (lf 11342766245) (lf 7379508360984463310872) (lf 11342766245) (lf 11342766245)) (node (lf 140200551866527) (lf 6124949611188743929864) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443613413) (lf 1153012772662345766) (lf 16443613413) (lf 16443613413))) (node (node (lf 94567463469188) (lf 3260771) (lf 94567463469188) (lf 94567463469188)) (node (lf 16040452267) (lf 116560312827956) (lf 16040452267) (lf 16040452267)) (node (lf 99135754527527676485877768) (lf 7674728314962298044424) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 140203773452495) (lf 1071961172301299768) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46730922074117) (lf 12080930868) (lf 46730922074117) (lf 46730922074117)) (node (lf 31339638464533) (lf 6641611585233067819048) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858284177) (lf 1062963870664622092) (lf 114912858284177) (lf 114912858284177)) (node (lf 70926621024313) (lf 1153055660864176244) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 2080579601) (lf 139647641436176) (lf 2080579601) (lf 2080579601)) (node (lf 34638576115755) (lf 950352988990685192) (lf 34638576115755) (lf 34638576115755)) (node (lf 680011) (lf 1098959680723943444) (lf 680011) (lf 680011)) (lf 17249067257)))) (node (node (node (node (lf 155659) (lf 3326217) (lf 155659) (lf 155659)) (node (lf 88255274414894044227608610) (lf 9371729694952907980816) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094124077) (lf 129756533260308) (lf 4094124077) (lf 4094124077)) (node (lf 1040479) (lf 1062942981553995812) (lf 1040479) (lf 1040479))) (node (node (lf 92919001325703) (lf 3211583) (lf 92919001325703) (lf 92919001325703)) (node (lf 102815948431499) (lf 98966650126366) (lf 102815948431499) (lf 102815948431499)) (node (lf 8657575993) (lf 6272631650169745866760) (lf 8657575993) (lf 8657575993)) (node (lf 1908841) (lf 9002812842170206535722) (lf 1908841) (lf 1908841))) (node (node (lf 113810124955787) (lf 3449251) (lf 113810124955787) (lf 113810124955787)) (node (lf 12953444497) (lf 139650862661696) (lf 12953444497) (lf 12953444497)) (node (lf 8560262142083443769480) (lf 7231790286609372577804) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577896691) (lf 129755123269692) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893331) (lf 17046986878) (lf 10268893331) (lf 10268893331)) (node (lf 93694038668630720082395158) (lf 7822320299542938452008) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 8781397854696597929998) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1007723))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (node (lf 34638576148527) (lf 1071972721200316458) (lf 34638576148527) (lf 34638576148527)) (node (lf 106994141370981130044981282) (lf 1153011673150717988) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793297612932) (lf 3457353) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11611234469) (lf 113260972589096) (lf 11611234469) (lf 11611234469)) (node (lf 117111478853765) (lf 8781397851398063046664) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925227) (lf 9445777894319919530026) (lf 1925227) (lf 1925227))) (node (node (lf 1140973577) (lf 3441023) (lf 1140973577) (lf 1140973577)) (node (lf 92487031301390908245950482) (lf 7600815249972386922526) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465414) (lf 765688906225369100) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905641205941) (lf 130857722298428) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 119307280490633) (lf 900827140743299136) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558581) (lf 7822347324439237607470) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777863) (lf 1062953975194042382) (lf 1777863) (lf 1777863)) (lf 70927023726655))) (node (node (node (lf 10000375941) (lf 3227943) (lf 10000375941) (lf 10000375941)) (node (lf 1384489) (lf 7084306412609045069848) (lf 1384489) (lf 1384489)) (node (lf 140200686117051) (lf 130856044576828) (lf 140200686117051) (lf 140200686117051)) (node (lf 8929278100447367282850) (lf 1099008062457282596) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624500363) (lf 3490133) (lf 13624500363) (lf 13624500363)) (node (lf 61027123585067) (lf 102266258800686) (lf 61027123585067) (lf 61027123585067)) (node (lf 13490512007) (lf 1098953083654176776) (lf 13490512007) (lf 13490512007)) (node (lf 130307833233580) (lf 104457765879864) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14026940553) (lf 878301993096364056) (lf 14026940553) (lf 14026940553)) (node (lf 31339638579237) (lf 9150404802561591132190) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 936825693676208140) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 1099008064604766276) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302559) (lf 86871082516496) (lf 1302559) (lf 1302559)) (node (lf 35737953443865) (lf 9371810780636921724982) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901657) (lf 9002749779680795328532) (lf 8120901657) (lf 8120901657)) (lf 1148555360443678910))) (node (node (node (lf 10134610055) (lf 3227955) (lf 10134610055) (lf 10134610055)) (node (lf 15637749927) (lf 7822239225953552613400) (lf 15637749927) (lf 15637749927)) (node (lf 140200551768223) (lf 7674476113383164837896) (lf 140200551768223) (lf 140200551768223)) (node (lf 16443547813) (lf 1071947978161750054) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789811215) (lf 3211625) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819226767) (lf 105565330604086) (lf 12819226767) (lf 12819226767)) (node (lf 128107132035271) (lf 9002947931467330224136) (lf 128107132035271) (lf 128107132035271)) (node (lf 1144045712696983726) (lf 129755525972024) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516071190675) (lf 12483584058) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325524299813) (lf 9371729708147047514152) (lf 64325524299813) (lf 64325524299813)) (node (lf 696403) (lf 9445777877827245113356) (lf 696403) (lf 696403)) (lf 113643491687329514818043960)) (node (node (lf 158333969612824) (lf 7379409277394614468624) (lf 158333969612824) (lf 158333969612824)) (node (lf 105015911276715) (lf 950373879711924232) (lf 105015911276715) (lf 105015911276715)) (node (lf 614427) (lf 129752304680980) (lf 614427) (lf 614427)) (lf 141304291852480)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 6863008529720864587792) (lf 99517413531813) (lf 99517413531813)) (node (lf 11658630518499585720364) (lf 129756533391396) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 17248755921) (lf 7231925407792333471780) (lf 17248755921) (lf 17248755921))) (node (node (lf 92918464454789) (lf 3375425) (lf 92918464454789) (lf 92918464454789)) (node (lf 129205167055019) (lf 109961766567966) (lf 129205167055019) (lf 129205167055019)) (node (lf 565315) (lf 7010501413119470108680) (lf 565315) (lf 565315)) (node (lf 7047028777) (lf 936842186350592042) (lf 7047028777) (lf 7047028777))) (node (node (lf 113811198697607) (lf 3187075) (lf 113811198697607) (lf 113811198697607)) (node (lf 12953395345) (lf 139651399532616) (lf 12953395345) (lf 12953395345)) (node (lf 876619) (lf 6272631652368769122316) (lf 876619) (lf 876619)) (node (lf 2007157) (lf 936856480001851452) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 900827139132686376) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407757334) (lf 9372062974519473537064) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 8781415869095107444750) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114816747))) (node (node (node (lf 2483101701) (lf 3211553) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 109961363914776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705583) (lf 129756533506098) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876163) (lf 129753378422820) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3457357) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125925) (lf 95669054717996) (lf 130303739125925) (lf 130303739125925)) (node (lf 1026930679425286276) (lf 7674611221371986198536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726091) (lf 97860561862706) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 878285499884830736) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602945179827) (lf 7600833264370896437278) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858300559) (lf 801717703244398604) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117027414004498612) (lf 1062957276950200382) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 972861642219094152) (lf 1144021520621748288) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558569) (lf 6863008549512073887796) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023635) (lf 1062963870798839822) (lf 2023635) (lf 2023635)) (lf 115457138711701987074490430))) (node (node (node (lf 13221666949) (lf 3162411) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 9150341748868272947224) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691307167) (lf 129756533604414) (lf 106115691307167) (lf 106115691307167)) (node (lf 7047258149) (lf 801731996895559718) (lf 7047258149) (lf 7047258149))) (node (node (lf 3020038157) (lf 3490135) (lf 3020038157) (lf 3020038157)) (node (lf 61026049777679) (lf 116559910174766) (lf 61026049777679) (lf 61026049777679)) (node (lf 1646665) (lf 1044909887320457224) (lf 1646665) (lf 1646665)) (node (lf 7449960495) (lf 15838183480) (lf 7449960495) (lf 7449960495))) (node (node (lf 10134659219) (lf 10940039198) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834773) (lf 9150422816960100646942) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436465225) (lf 1152998479011217420) (lf 5436465225) (lf 5436465225)) (node (lf 17114783975) (lf 1071986467645800528) (lf 17114783975) (lf 17114783975))) (node (node (lf 87421577519247) (lf 98965710602256) (lf 87421577519247) (lf 87421577519247)) (node (lf 94298575369917379513745432) (lf 7822284280641524072506) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14564368537) (lf 9002776801278559600660) (lf 14564368537) (lf 14564368537)) (lf 8658083905))) (node (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 7379562404179991855128) (lf 128104447385737) (lf 128104447385737)) (node (lf 9371810785588751483038) (lf 6051171642093026263048) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7449927719) (lf 8560226090190170095654) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863667727) (lf 3285391) (lf 43433863667727) (lf 43433863667727)) (node (lf 96218744414351) (lf 136351656640566) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035269) (lf 9445777875628221857800) (lf 128107132035269) (lf 128107132035269)) (node (lf 9372022478413690945710) (lf 1071971067906097208) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117108257235077) (lf 12885450816) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573477) (lf 7379508369780556333096) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728707) (lf 9445831921022773657612) (lf 1728707) (lf 1728707)) (lf 136905775554793)) (node (node (lf 303139) (lf 6715371526736136437776) (lf 303139) (lf 303139)) (node (lf 102816351084699) (lf 950352989259120652) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810635) (lf 9002947938064399990804) (lf 1810635) (lf 1810635)) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 9371810759746200797200) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356244511) (lf 950357389318963242) (lf 35738356244511) (lf 35738356244511)) (node (lf 17181671632) (lf 90163980468260) (lf 17181671632) (lf 17181671632))) (node (node (lf 110512261111941) (lf 3522881) (lf 110512261111941) (lf 110512261111941)) (node (lf 8633913990596238000266) (lf 139648580960286) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663171) (lf 8781388844198808289288) (lf 1663171) (lf 1663171)) (node (lf 136904835899561) (lf 1098971775351849002) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105564794585232) (lf 136353669906516) (lf 105564794585232) (lf 105564794585232)) (node (lf 1053955576127045770) (lf 7674584201973245181964) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528305913909) (lf 1044949469739221052) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159239) (lf 927848737299611694) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 9372062976718496792620) (lf 100617327796375) (lf 100617327796375)) (node (lf 729111) (lf 882783596854050830) (lf 729111) (lf 729111)) (lf 1144052310303654074))) (node (node (node (lf 4630618117) (lf 3178789) (lf 4630618117) (lf 4630618117)) (node (lf 127005875314855) (lf 139648178307096) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216672799) (lf 15838371896) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892547) (lf 8560145024297365651492) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3440975) (lf 9597722763) (lf 9597722763)) (node (lf 15906218125) (lf 105564659515436) (lf 15906218125) (lf 15906218125)) (node (lf 5302198343) (lf 7674647250169005228040) (lf 5302198343) (lf 5302198343)) (node (lf 16040943787) (lf 1153019369732112434) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956877) (lf 13087408144) (lf 9731956877) (lf 9731956877)) (node (lf 133603213631667) (lf 7084333437505344225310) (lf 133603213631667) (lf 133603213631667)) (node (lf 113813078204559) (lf 76969840934924) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117027413064843444) (lf 8781695118660283990078) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 3959676955) (lf 1117009268907638868) (lf 3959676955) (lf 3959676955)) (node (lf 66524279136297) (lf 7822284277342989189172) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023575) (lf 1099008060980887566) (lf 2023575) (lf 2023575)) (lf 141304358953199))) (node (node (node (lf 1006706695) (lf 3309867) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999397) (lf 9371729699350954491928) (lf 57728185999397) (lf 57728185999397)) (node (lf 105015911309471) (lf 134156258009204) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906709733) (lf 1044926379994841126) (lf 15906709733) (lf 15906709733))) (node (node (lf 774698310208405636) (lf 3318163) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11142328850567594819598) (lf 102266661453876) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 99135754527527676485877828) (lf 7674701293364533772296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449731119) (lf 882809985133166648) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 11544059948) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412501) (lf 9150485867354883948574) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436416017) (lf 8560172032700990390284) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 1153051262549229672) (lf 2039929) (lf 2039929))) (node (node (lf 104464276209814) (lf 109960827043856) (lf 104464276209814) (lf 104464276209814)) (node (lf 1531963) (lf 9371873836529263165504) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 9002812830075578630164) (lf 16711885001) (lf 16711885001)) (lf 1056889))) (node (node (node (lf 22541666230281) (lf 3211577) (lf 22541666230281) (lf 22541666230281)) (node (lf 32438747504683) (lf 7822320290746845429784) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738356260921) (lf 7674485120582419595272) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638257863) (lf 8781695105466144456742) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365067) (lf 3457393) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384938639) (lf 113262180548666) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668971721) (lf 6272532573176966791180) (lf 128107668971721) (lf 128107668971721)) (node (lf 8657903697) (lf 1153049056546455608) (lf 8657903697) (lf 8657903697))) (node (node (lf 954846693886673028) (lf 13422362691) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134152566751396) (lf 7084369471799921393704) (lf 134152566751396) (lf 134152566751396)) (node (lf 64327135043605) (lf 7010501416418004992014) (lf 64327135043605) (lf 64327135043605)) (lf 1153058410315284712)) (node (node (lf 1351843) (lf 9371702673355143708688) (lf 1351843) (lf 1351843)) (node (lf 1126004372998078618) (lf 950367282910494732) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056403) (lf 747687701855387684) (lf 2056403) (lf 2056403)) (lf 3326211))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 6862972500923845558288) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738222026797) (lf 116008409301012) (lf 35738222026797) (lf 35738222026797)) (node (lf 1126020867216195738) (lf 9445480653445977653284) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 79791760605864921497911300) (lf 3195197) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 92369580261406) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 4362575929) (lf 7674512142180183867400) (lf 4362575929) (lf 4362575929)) (node (lf 16577781927) (lf 9445804913718660546598) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124972175) (lf 3375481) (lf 113810124972175) (lf 113810124972175)) (node (lf 11745468561) (lf 113262583201856) (lf 11745468561) (lf 11745468561)) (node (lf 7969930299079227113608) (lf 8781289767206029213708) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1657395038999347280) (lf 882809985133166652) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 2080579607) (lf 14228676692) (lf 2080579607) (lf 2080579607)) (node (lf 31339772796967) (lf 7379562412976084877352) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307415701) (lf 7010510423617259749390) (lf 119311307415701) (lf 119311307415701)) (lf 2056315))) (node (node (node (lf 1597579) (lf 3277077) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 92369177608216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356146207) (lf 950373881993625642) (lf 35738356146207) (lf 35738356146207)) (node (lf 876647) (lf 129753378390052) (lf 876647) (lf 876647))) (node (node (lf 6198790635083801870468) (lf 3375433) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124898317) (lf 102265856147496) (lf 33538124898317) (lf 33538124898317)) (node (lf 5704818693) (lf 7674593206973476683784) (lf 5704818693) (lf 5704818693)) (node (lf 1049465172316979368) (lf 8560226092389193351210) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9346855575561) (lf 3359103) (lf 9346855575561) (lf 9346855575561)) (node (lf 63225878470707) (lf 6862945487022662680606) (lf 63225878470707) (lf 63225878470707)) (node (lf 182524299477004) (lf 8560036924712169029644) (lf 182524299477004) (lf 182524299477004)) (node (lf 136905641320629) (lf 129757942186044) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 31337759285257) (lf 1144021519950659638) (lf 31337759285257) (lf 31337759285257)) (node (lf 1107986125593821334) (lf 7084387489496965791790) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974871) (lf 936826793187835918) (lf 974871) (lf 974871)) (lf 208915397509180))) (node (node (node (lf 10000343173) (lf 3326245) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 6641584554839210524696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691405495) (lf 116011630624828) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990851) (lf 8781695104366632828964) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3391829) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 139649520484396) (lf 25841409253391) (lf 25841409253391)) (node (lf 98531217785703672605851654) (lf 1044909887320424456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307833233580) (lf 1062953977609961522) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9731940489) (lf 10939990040) (lf 9731940489) (lf 9731940489)) (node (lf 8929061901273685835922) (lf 9150395795362336374814) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071971074416656526) (lf 1152998479011184652) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523800631) (lf 1062963874422718532) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550627475) (lf 7084234350616960499728) (lf 12550627475) (lf 12550627475)) (node (lf 31339638497305) (lf 9371783759039157452854) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973385241) (lf 738671706507608084) (lf 5973385241) (lf 5973385241)) (lf 1153061709118619838))) (node (node (node (lf 10134560903) (lf 3522863) (lf 10134560903) (lf 10134560903)) (node (lf 92919941079177) (lf 9150395792063801491480) (lf 92919941079177) (lf 92919941079177)) (node (lf 105015642808479) (lf 630578718380752904) (lf 105015642808479) (lf 105015642808479)) (node (lf 15906676933) (lf 882796790993616934) (lf 15906676933) (lf 15906676933))) (node (node (lf 94567664820356) (lf 3309923) (lf 94567664820356) (lf 94567664820356)) (node (lf 12819226791) (lf 136351522422836) (lf 12819226791) (lf 12819226791)) (node (lf 99135754527527676485861384) (lf 8560226073697495678984) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203773452463) (lf 1098982770468175928) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801155093) (lf 13087703092) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864357) (lf 6715398561528040243240) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448465) (lf 8781587004781436207116) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445950943320) (lf 9445831974898843418734) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 4362330137) (lf 6198817656675055681552) (lf 4362330137) (lf 4362330137)) (node (lf 67624193450027) (lf 116007603994632) (lf 67624193450027) (lf 67624193450027)) (node (lf 1007699) (lf 1153002877057695764) (lf 1007699) (lf 1007699)) (lf 141304358969537)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 7379508356586416799760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575925) (lf 1098994317488193556) (lf 4362575925) (lf 4362575925)) (node (lf 778271) (lf 9445498667844487168036) (lf 778271) (lf 778271))) (node (node (lf 110511187370119) (lf 3244351) (lf 110511187370119) (lf 110511187370119)) (node (lf 129205167038635) (lf 100066161770526) (lf 129205167038635) (lf 129205167038635)) (node (lf 11806492703664705601592) (lf 6567779555349635563528) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121032805) (lf 9445534699940041080874) (lf 8121032805) (lf 8121032805))) (node (node (lf 113811198697611) (lf 3473785) (lf 113811198697611) (lf 113811198697611)) (node (lf 12953428137) (lf 113263120072776) (lf 12953428137) (lf 12953428137)) (node (lf 8560262142083443753096) (lf 7674512144379207122956) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443662515) (lf 1071961172301299772) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671562903) (lf 17047249022) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123407855654) (lf 9150485872852442087464) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 9445480641351349747726) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1007675))) (node (node (node (lf 1089541) (lf 3473695) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 100065759117336) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638576148511) (lf 1098994318964588586) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892581) (lf 855774093315112996) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399558) (lf 3375437) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11611234445) (lf 116559507521576) (lf 11611234445) (lf 11611234445)) (node (lf 125907571875973) (lf 9445480638052814864392) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960491) (lf 1071986465095663658) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361898505) (lf 3473791) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031319405306755432466) (lf 7822176178857304195102) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100948774286038799349235726) (lf 7674611223571009454092) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905641074869) (lf 134156257230908) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84122707067016) (lf 927847081589628992) (lf 84122707067016) (lf 84122707067016)) (node (lf 31339772813353) (lf 9150512897748741242926) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023641) (lf 8781505941087655018510) (lf 2023641) (lf 2023641)) (lf 115457138711704186634747998))) (node (node (node (lf 11074117765) (lf 3260711) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174565) (lf 7379454317788934766616) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691372719) (lf 134154579509308) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876069) (lf 1153051257985826852) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810447) (lf 105564793733166) (lf 61026049810447) (lf 61026049810447)) (node (lf 15503843527) (lf 1152996279987929096) (lf 15503843527) (lf 15503843527)) (node (lf 15906668716) (lf 107756703416376) (lf 15906668716) (lf 15906668716))) (node (node (lf 936828446616682632) (lf 878307490654584856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638579221) (lf 9371765731446508404766) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465225) (lf 1044912086343712780) (lf 5436465225) (lf 5436465225)) (node (lf 16712130743) (lf 1153051260133310532) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080595983) (lf 92368640737296) (lf 2080595983) (lf 2080595983)) (node (lf 66524816023593) (lf 9150539923744552026166) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777877) (lf 747678906030800916) (lf 1777877) (lf 1777877)) (lf 2105473))) (node (node (node (lf 11208351879) (lf 3277107) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 9150404799263056248856) (lf 128104447402121) (lf 128104447402121)) (node (lf 7084410014100092207262) (lf 8559919828922833928200) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369543845) (lf 1098969576328626214) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863553039) (lf 3228009) (lf 43433863553039) (lf 43433863553039)) (node (lf 16040583343) (lf 109963377180726) (lf 16040583343) (lf 16040583343)) (node (lf 114912455614601) (lf 9445669789237164769288) (lf 114912455614601) (lf 114912455614601)) (node (lf 1076488969238724782) (lf 1153029265336860728) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117108257235091) (lf 13087752250) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325524299797) (lf 6715425583125804515368) (lf 64325524299797) (lf 64325524299797)) (node (lf 942163) (lf 1071986463082397708) (lf 942163) (lf 942163)) (lf 113643749955258445145505848)) (node (node (lf 158333969612816) (lf 9150296708473952649232) (lf 158333969612816) (lf 158333969612816)) (node (lf 105015911276699) (lf 1044951121154342920) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007643) (lf 1098959680723976212) (lf 1007643) (lf 1007643)) (lf 3162371)))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1335429) (lf 1335429)) (node (lf 99517145063557) (lf 9371765723749927010320) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564735) (lf 950352991003951142) (lf 1564735) (lf 1564735)) (node (lf 140752254075088) (lf 1062947379600572452) (lf 140752254075088) (lf 140752254075088))) (node (node (lf 110510650499205) (lf 3408193) (lf 110510650499205) (lf 110510650499205)) (node (lf 6862972516324592599178) (lf 113260301500446) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 581699) (lf 7674584199774221926408) (lf 581699) (lf 581699)) (node (lf 66527500509225) (lf 1044928579018096682) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113811198828687) (lf 3219847) (lf 113811198828687) (lf 113811198828687)) (node (lf 105564794618024) (lf 116562057658446) (lf 105564794618024) (lf 105564794618024)) (node (lf 614411) (lf 6567779557548658819084) (lf 614411) (lf 614411)) (node (lf 7852679253) (lf 1044942872669356092) (lf 7852679253) (lf 7852679253))) (node (node (lf 12282159251) (lf 1116999921246863400) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 7600896322462261133356) (lf 105015642841255) (lf 105015642841255)) (node (lf 729171) (lf 7010564466812788293646) (lf 729171) (lf 729171)) (lf 17114816699))) (node (node (node (lf 4630585349) (lf 3244321) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 113259898847256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705567) (lf 14160461880) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876131) (lf 1071946878650122276) (lf 1876131) (lf 1876131))) (node (node (lf 2885787659) (lf 3490125) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125901) (lf 98967589650476) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412670170696942895236) (lf 8560054936911655288840) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726059) (lf 882803388063350834) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957261) (lf 9663963152) (lf 5435957261) (lf 5435957261)) (node (lf 102816485367955) (lf 9371720695450234617886) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405666967751) (lf 8560090967907697573900) (lf 131405666967751) (lf 131405666967751)) (node (lf 1117027414004367540) (lf 1062963874020065342) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 118757524684936) (lf 954873085252239432) (lf 118757524684936) (lf 118757524684936)) (node (lf 35737953558553) (lf 9150404814656219037748) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728663) (lf 8781587005880947834894) (lf 1728663) (lf 1728663)) (lf 115457101795695841518534718))) (node (node (node (lf 13221798021) (lf 3195179) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 9371702677753190219800) (lf 57728185999399) (lf 57728185999399)) (node (lf 140200686117039) (lf 129756533653572) (lf 140200686117039) (lf 140200686117039)) (node (lf 7852564549) (lf 91263492096038) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887652990688889487364) (lf 3359067) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61027123585039) (lf 136351119769646) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535120437257) (lf 129751499374600) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927759) (lf 130849266171960) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 13087522846) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299827) (lf 9371783745845017919518) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535523123217) (lf 7674701295563557027852) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114783927) (lf 1153051260938616912) (lf 17114783927) (lf 17114783927))) (node (node (lf 105014032031887) (lf 100065222246416) (lf 105014032031887) (lf 105014032031887)) (node (lf 94300641436780481776877608) (lf 9150449853951027707962) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1777865) (lf 801722101290909716) (lf 1777865) (lf 1777865)) (lf 8658083961))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637749897) (lf 7600923333064909127704) (lf 15637749897) (lf 15637749897)) (node (lf 9371810785588483047582) (lf 639585917635510280) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6912794663) (lf 1062963872409452582) (lf 6912794663) (lf 6912794663))) (node (node (lf 81604190059559036492267526) (lf 3375473) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403384971431) (lf 139650191573046) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455598217) (lf 1071986462813962248) (lf 114912455598217) (lf 114912455598217)) (node (lf 8657952873) (lf 1098992666072973368) (lf 8657952873) (lf 8657952873))) (node (node (lf 117110136316053) (lf 13087801408) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573461) (lf 9150395800859894513704) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990867) (lf 7674512145478718750734) (lf 1990867) (lf 1990867)) (lf 141303956300009)) (node (node (lf 319523) (lf 7084306408210998558736) (lf 319523) (lf 319523)) (node (lf 138001260109995) (lf 950357387305697292) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056413) (lf 1153051256912085012) (lf 2056413) (lf 2056413)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 7600959357463881646096) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956091) (lf 116009885696042) (lf 69823350956091) (lf 69823350956091)) (node (lf 17181638864) (lf 855774093315080228) (lf 17181638864) (lf 17181638864))) (node (node (lf 92919001391241) (lf 3547567) (lf 92919001391241) (lf 92919001391241)) (node (lf 8633913991695749628042) (lf 94569274638376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1613893) (lf 9445471630853560107016) (lf 1613893) (lf 1613893)) (node (lf 128108474212521) (lf 855777391849996330) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7600842271574581174410) (lf 3441021) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 105564660367504) (lf 139652204838996) (lf 105564660367504) (lf 105564660367504)) (node (lf 5033730061) (lf 8560027917512914272268) (lf 5033730061) (lf 5033730061)) (node (lf 7852564565) (lf 129756331376700) (lf 7852564565) (lf 7852564565))) (node (node (lf 6715326495144419672198) (lf 1144021519413788718) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418983) (lf 7084360467899201519662) (lf 135801968418983) (lf 135801968418983)) (node (lf 680007) (lf 1044913185855307790) (lf 680007) (lf 680007)) (lf 8658001981))) (node (node (node (lf 2483200005) (lf 3195173) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 6198817661073102192664) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823216607263) (lf 15839420472) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892515) (lf 8560226089090658467876) (lf 1892515) (lf 1892515))) (node (node (lf 10403029131) (lf 3457359) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 109962706092076) (lf 130303739076749) (lf 130303739076749)) (node (lf 6912811079) (lf 74770817679368) (lf 6912811079) (lf 6912811079)) (node (lf 16846250155) (lf 855781789896507442) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697059469) (lf 900827137522073616) (lf 114908697059469) (lf 114908697059469)) (node (lf 6863008549520194945170) (lf 7600842271570151194654) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405532717199) (lf 1044912086343680012) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023543) (lf 1071986466437840958) (lf 2023543) (lf 2023543))) (node (node (lf 3959644171) (lf 1144030866671910996) (lf 3959644171) (lf 3959644171)) (node (lf 66524279136281) (lf 9150449850652492824628) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108004269683425430) (lf 1153051256509431822) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 141304358887615))) (node (node (node (lf 2617319431) (lf 3375405) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 6715425574329711493144) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200551866551) (lf 140753327775872) (lf 140200551866551) (lf 140200551866551)) (node (lf 16443580645) (lf 129753512607782) (lf 16443580645) (lf 16443580645))) (node (node (lf 79174300680324) (lf 3514795) (lf 79174300680324) (lf 79174300680324)) (node (lf 11745452199) (lf 105565196386356) (lf 11745452199) (lf 11745452199)) (node (lf 99135164195684672269221896) (lf 8560145008904202862600) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 69826438094895) (lf 936853181466918968) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7748434236364146507923) (lf 13087637548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 9150512888952648220702) (lf 33538930286629) (lf 33538930286629)) (node (lf 663569) (lf 1062957273594757132) (lf 663569) (lf 663569)) (node (lf 70926621122665) (lf 9445831971600308535400) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 104464276209806) (lf 113259361976336) (lf 104464276209806) (lf 104464276209806)) (node (lf 34638710399027) (lf 9150539929242110165056) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564270233) (lf 9445534687845413175316) (lf 14564270233) (lf 14564270233)) (lf 8658034753))) (node (node (node (lf 40133852274697) (lf 3277113) (lf 40133852274697) (lf 40133852274697)) (node (lf 58827831877675) (lf 9150485864056349065240) (lf 58827831877675) (lf 58827831877675)) (node (lf 4362592317) (lf 1062927586511929352) (lf 4362592317) (lf 4362592317)) (node (lf 15638257831) (lf 9445777892120896274470) (lf 15638257831) (lf 15638257831))) (node (node (lf 113809185431691) (lf 3482023) (lf 113809185431691) (lf 113809185431691)) (node (lf 131404458745999) (lf 116560715481146) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311039013001) (lf 639588116927201292) (lf 119311039013001) (lf 119311039013001)) (node (lf 1657395038999347280) (lf 130857722298424) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 954862087250813074) (lf 13423370312) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134152566751380) (lf 7822239234749645635624) (lf 134152566751380) (lf 134152566751380)) (node (lf 12544308436063486623812) (lf 7674584203072756809742) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1153058410315284696)) (node (node (lf 1368227) (lf 6715389541134645952528) (lf 1368227) (lf 1368227)) (node (lf 1126004372998013082) (lf 1044951121422778380) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728667) (lf 747687702123823140) (lf 1728667) (lf 1728667)) (lf 3350935))))) (node (node (node (node (node (lf 90119) (lf 3260681) (lf 90119) (lf 90119)) (node (lf 55528894308389) (lf 7084333429808762830864) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362575931) (lf 116008409333780) (lf 4362575931) (lf 4362575931)) (node (lf 1810645) (lf 765702100364902436) (lf 1810645) (lf 1810645))) (node (node (lf 79791760605869319544422404) (lf 3244349) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90068884532267569981440010) (lf 94568603549726) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 70922862567481) (lf 1062930885046861832) (lf 70922862567481) (lf 70922862567481)) (node (lf 15503777959) (lf 801734195918815274) (lf 15503777959) (lf 15503777959))) (node (node (lf 113811198713999) (lf 3408249) (lf 113811198713999) (lf 113811198713999)) (node (lf 12953444521) (lf 116561118134336) (lf 12953444521) (lf 12953444521)) (node (lf 8560226109437932765320) (lf 9445372553860781031436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 202318730297424) (lf 936853181466918972) (lf 202318730297424) (lf 202318730297424))) (node (node (lf 3691192343) (lf 16644333688) (lf 3691192343) (lf 3691192343)) (node (lf 34638441930791) (lf 7600923341861002149928) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 7674593210272011567118) (lf 121510330671253) (lf 121510330671253)) (lf 1040507))) (node (node (node (lf 1335443) (lf 3359007) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 94568200896536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823350956079) (lf 1044951123436044330) (lf 69823350956079) (lf 69823350956079)) (node (lf 942183) (lf 1071946878650089508) (lf 942183) (lf 942183))) (node (node (lf 7379382255801213173892) (lf 3408201) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538124849165) (lf 105564391079976) (lf 33538124849165) (lf 33538124849165)) (node (lf 97926681115941660810297348) (lf 8560036922513145774088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117020816129196200) (lf 1062963872677888042) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1140973581) (lf 3383707) (lf 1140973581) (lf 1140973581)) (node (lf 92484965266054652776169490) (lf 7084306415907579953182) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1695823) (lf 1062940780920094732) (lf 1695823) (lf 1695823)) (node (lf 134706483601589) (lf 1099005860212703292) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3825410057) (lf 878307492936286266) (lf 3825410057) (lf 3825410057)) (node (lf 1107989974220062870) (lf 7600923345159537033262) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103367511432038938879508502) (lf 129751902027790) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 208915800162364))) (node (node (node (lf 11074084997) (lf 3162407) (lf 11074084997) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 6715371531134182948888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691405487) (lf 127557509644348) (lf 106115691405487) (lf 106115691405487)) (node (lf 1990819) (lf 9445777891021384646692) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3424597) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810471) (lf 98967723868206) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893181639) (lf 129751499341832) (lf 13893181639) (lf 13893181639)) (node (lf 130307833233580) (lf 9445588747533616136242) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114908697043081) (lf 10201096216) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482805) (lf 6863008537417445982238) (lf 1482805) (lf 1482805)) (node (lf 1071971074416623758) (lf 855760899175579660) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16712130803) (lf 1062977068562448452) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 7822104113566684741648) (lf 12550627467) (lf 12550627467)) (node (lf 66524279119913) (lf 7600923349557583544374) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901705) (lf 738671706776043540) (lf 8120901705) (lf 8120901705)) (lf 1153061709118554302))) (node (node (node (lf 11208302727) (lf 3162419) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402149) (lf 7084369463003828371480) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551833775) (lf 630578718649188360) (lf 140200551833775) (lf 140200551833775)) (node (lf 15906676901) (lf 1044926379994873894) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3342691) (lf 1171471) (lf 1171471)) (node (lf 11745419407) (lf 139650057355316) (lf 11745419407) (lf 11745419407)) (node (lf 114912455614661) (lf 1062963870396186632) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773255855) (lf 936856480001851448) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10182836929063844724740) (lf 12215148598) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325255864341) (lf 6862972514117985091624) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027399313) (lf 1062977064804352012) (lf 14027399313) (lf 14027399313)) (lf 113643749955258445950943288)) (node (node (lf 4362330129) (lf 6420178585559972954128) (lf 4362330129) (lf 4362330129)) (node (lf 94905178124558541550665754) (lf 116007604027400) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 679963) (lf 855765297222090772) (lf 679963) (lf 679963)) (lf 17249067201)))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 1106053) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 9150395787665754980368) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575917) (lf 950352990869733412) (lf 4362575917) (lf 4362575917)) (node (lf 14832836817) (lf 801730897383931940) (lf 14832836817) (lf 14832836817))) (node (node (lf 110512261111943) (lf 3277119) (lf 110512261111943) (lf 110512261111943)) (node (lf 129204227498123) (lf 102265185058846) (lf 129204227498123) (lf 129204227498123)) (node (lf 17248559295) (lf 738665109437841416) (lf 17248559295) (lf 17248559295)) (node (lf 8121032777) (lf 93462515351594) (lf 8121032777) (lf 8121032777))) (node (node (lf 96217938911367) (lf 3506553) (lf 96217938911367) (lf 96217938911367)) (node (lf 11611218065) (lf 116561655005256) (lf 11611218065) (lf 11611218065)) (node (lf 1663051) (lf 8559955859918876213260) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 1098982770468175932) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893319) (lf 864777994370547742) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 9150512894450206359592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 7674611224670521081870) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523833403))) (node (node (node (lf 872488965) (lf 3490079) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 102264782405656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705591) (lf 1153037514493132842) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925349) (lf 936838887815741476) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399556) (lf 3391821) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15906218155) (lf 136350717116456) (lf 15906218155) (lf 15906218155)) (node (lf 1026937276696404162) (lf 765686707202113544) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040960235) (lf 1099008062859935786) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435957263) (lf 3506559) (lf 5435957263) (lf 5435957263)) (node (lf 102816619602099) (lf 9150341752166807830558) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929465358) (lf 8560054939110678544396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 134705544077493) (lf 140753327095868) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 972861642219094152) (lf 954870336271843392) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772813337) (lf 9150539919346505515054) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777815) (lf 9445588727742406836238) (lf 1777815) (lf 1777815)) (lf 115457138711704186634616894))) (node (node (node (lf 13221601413) (lf 3309863) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 7600815246673852039192) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691372703) (lf 140746078969916) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852597349) (lf 8560054953404329705510) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3408215) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 109962840309806) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893165191) (lf 855758700152324104) (lf 13893165191) (lf 13893165191)) (node (lf 1957999) (lf 114354578489400) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 900827138058944536) (lf 1204243) (lf 1204243)) (node (lf 64325255864371) (lf 7084387480700872769566) (lf 64325255864371) (lf 64325255864371)) (node (lf 663631) (lf 129751767810060) (lf 663631) (lf 663631)) (node (lf 17114783987) (lf 1062977069367754832) (lf 17114783987) (lf 17114783987))) (node (node (lf 4228112399) (lf 94567664025616) (lf 4228112399) (lf 4228112399)) (node (lf 66524816023577) (lf 7379562422871689527354) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368585) (lf 6567806583544469602324) (lf 14564368585) (lf 14564368585)) (lf 8658083961))) (node (node (node (lf 13355835527) (lf 3359031) (lf 13355835527) (lf 13355835527)) (node (lf 11342749833) (lf 7379535382582227583000) (lf 11342749833) (lf 11342749833)) (node (lf 9371810785588751548590) (lf 1062926487000285192) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7449944167) (lf 1153012772662378534) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789794827) (lf 3309929) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040452239) (lf 113261912113206) (lf 16040452239) (lf 16040452239)) (node (lf 128106595147913) (lf 1062977064535916552) (lf 128106595147913) (lf 128106595147913)) (node (lf 1144045712696787118) (lf 1044949469739221048) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117110136283283) (lf 12885426211) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987297813) (lf 6862999535715749363752) (lf 64324987297813) (lf 64324987297813)) (node (lf 679955) (lf 1099008060846669836) (lf 679955) (lf 679955)) (lf 113643749955257345633878072)) (node (node (lf 1297071879068254224) (lf 9371657637358869921808) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 105015911211163) (lf 129756533161992) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844098957338) (lf 1153002877057728532) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 7379562399781945344016) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356244535) (lf 116009617293350) (lf 35738356244535) (lf 35738356244535)) (node (lf 14765719760) (lf 9002812838871671652388) (lf 14765719760) (lf 14765719760))) (node (node (lf 92919001325701) (lf 3440961) (lf 92919001325701) (lf 92919001325701)) (node (lf 8633913991695816810658) (lf 116558836432926) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1614019) (lf 8560027915313891016712) (lf 1614019) (lf 1614019)) (node (lf 108807751456828358694338600) (lf 129753781043242) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 6420178585566483398790) (lf 3375485) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 95669055717520) (lf 136353267253326) (lf 95669055717520) (lf 95669055717520)) (node (lf 15772278987) (lf 738667308461096972) (lf 15772278987) (lf 15772278987)) (node (lf 8121131093) (lf 129755525972028) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546503) (lf 864786790463569966) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841239) (lf 9371783753541599313964) (lf 105015642841239) (lf 105015642841239)) (node (lf 729159) (lf 78069352562702) (lf 729159) (lf 729159)) (lf 16846315707))) (node (node (node (lf 1409392645) (lf 3277089) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 116558433779736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638307647519) (lf 116011227922488) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925351) (lf 1098968476816998436) (lf 1925351) (lf 1925351))) (node (node (lf 2885804043) (lf 3359055) (lf 2885804043) (lf 2885804043)) (node (lf 11611185293) (lf 100067101294636) (lf 11611185293) (lf 11611185293)) (node (lf 1026937276495052932) (lf 1062942979674947592) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846282987) (lf 129754317914162) (lf 16846282987) (lf 16846282987))) (node (node (lf 5435957257) (lf 10939924496) (lf 5435957257) (lf 5435957257)) (node (lf 133603213615283) (lf 6715398556030482104350) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858267791) (lf 1062947377989959692) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150688575524852891828) (lf 9002947961154144174142) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 118757524668552) (lf 1117002671837872200) (lf 118757524668552) (lf 118757524668552)) (node (lf 66524816023607) (lf 7379562419573154644020) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023623) (lf 1062977064938569742) (lf 2023623) (lf 2023623)) (lf 141304358985975))) (node (node (node (lf 7231862348606289805445) (lf 3244331) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 7084333434206809341976) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200686117023) (lf 129756533751888) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852564517) (lf 855775192826708006) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 3391835) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328850567594852390) (lf 139649654702126) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729259970569) (lf 1071931485487333384) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735119) (lf 134148203708472) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 11275624488) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 7600923336363444011038) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465169) (lf 8560145011103226118156) (lf 5436465169) (lf 5436465169)) (node (lf 16577781943) (lf 1071986469256413288) (lf 16577781943) (lf 16577781943))) (node (node (lf 105014031999119) (lf 102264245534736) (lf 105014031999119) (lf 105014031999119)) (node (lf 94300641405253634983526424) (lf 9371810782835944980538) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 2040025) (lf 801722101559345172) (lf 2040025) (lf 2040025)) (lf 70927023808577))) (node (node (node (lf 1122313) (lf 3522871) (lf 1122313) (lf 1122313)) (node (lf 1044928033423917192) (lf 9150449835259330035736) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9371806279240076607646) (lf 639585917903945736) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16040927463) (lf 9445669805729839185958) (lf 16040927463) (lf 16040927463))) (node (node (lf 81605370723237347941498886) (lf 3408241) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105904783) (lf 105565599039546) (lf 105015105904783) (lf 105015105904783)) (node (lf 128107668906181) (lf 1099008060578234376) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944145) (lf 1153035862406725688) (lf 7449944145) (lf 7449944145))) (node (node (lf 117110136283269) (lf 13422362659) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322458773) (lf 9371756729744811786280) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728659) (lf 6567779558648170446862) (lf 1728659) (lf 1728659)) (lf 141303956283625)) (node (node (lf 352291) (lf 7600815242275805528080) (lf 352291) (lf 352291)) (node (lf 855786745484361882) (lf 116007872430092) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810587) (lf 9445831925420820168724) (lf 1810587) (lf 1810587)) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3178773) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 7822320286348798918672) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738356211759) (lf 116009885728810) (lf 35738356211759) (lf 35738356211759)) (node (lf 843877) (lf 882795691481956388) (lf 843877) (lf 843877))) (node (node (lf 110511187435657) (lf 3178821) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 95668786282536) (lf 1417261) (lf 1417261)) (node (lf 5704851525) (lf 6272640657369000624136) (lf 5704851525) (lf 5704851525)) (node (lf 136904835670185) (lf 129753781076010) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7600842271574581174406) (lf 3473789) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1466419) (lf 139654620758136) (lf 1466419) (lf 1466419)) (node (lf 5436383245) (lf 1062939681408450572) (lf 5436383245) (lf 5436383245)) (node (lf 7852433461) (lf 1071971067906097212) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 878307492667850806) (lf 1253401) (lf 1253401)) (node (lf 855784546461073558) (lf 9150395804158429397038) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974931) (lf 129751901995022) (lf 974931) (lf 974931)) (lf 208915800211572))) (node (node (node (lf 4630683653) (lf 3227941) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 6715326495137909162008) (lf 127005875364007) (lf 127005875364007)) (node (lf 96111964126363120197550110) (lf 134154579509304) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1990891) (lf 1062963872275234852) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3490127) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 113261241024556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 4899528711) (lf 855758700152291336) (lf 4899528711) (lf 4899528711)) (node (lf 15772246187) (lf 129754317946930) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956873) (lf 1116999919636250640) (lf 9731956873) (lf 9731956873)) (node (lf 8929061901273753084066) (lf 9150368773764572102686) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 131405532684431) (lf 129751767777292) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523817079) (lf 9445804926912800079934) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671579283) (lf 83572547584016) (lf 10671579283) (lf 10671579283)) (node (lf 35737953542185) (lf 9150485879449511854132) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 9003083042754686468110) (lf 1777753) (lf 1777753)) (lf 140204578889919))) (node (node (node (lf 2617368583) (lf 3391789) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999369) (lf 6862999526919656341528) (lf 57728185999369) (lf 57728185999369)) (node (lf 105015911243935) (lf 5460866824533992112136) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638241477) (lf 1071947978161717286) (lf 15638241477) (lf 15638241477))) (node (node (lf 774698310208405636) (lf 3162467) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226795) (lf 109963242962996) (lf 12819226795) (lf 12819226795)) (node (lf 99135754491495030974873608) (lf 1062953974791389192) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 140203773485263) (lf 1044939574134423608) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1220629) (lf 11677319203) (lf 1220629) (lf 1220629)) (node (lf 33538930286613) (lf 9150539910550412492830) (lf 33538930286613) (lf 33538930286613)) (node (lf 5436416017) (lf 8781532961585907662860) (lf 5436416017) (lf 5436416017)) (node (lf 70926621122617) (lf 1099009166800748654) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 104464276177038) (lf 116557896908816) (lf 104464276177038) (lf 104464276177038)) (node (lf 34638710399019) (lf 9150539933640156676168) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711884953) (lf 81367887446036) (lf 16711884953) (lf 16711884953)) (lf 1056833))) (node (node (node (lf 40134926016521) (lf 3359035) (lf 40134926016521) (lf 40134926016521)) (node (lf 90067113590792198824411146) (lf 7822347312344609701912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 70922862583869) (lf 6272559592575707807752) (lf 70922862583869) (lf 70922862583869)) (node (lf 16577847527) (lf 1071986464827228198) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365063) (lf 3506545) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959233624260750) (lf 136351925076026) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035209) (lf 7010402336126691033100) (lf 128107132035209) (lf 128107132035209)) (node (lf 202318730346600) (lf 134156257230904) (lf 202318730346600) (lf 202318730346600))) (node (node (lf 954862087049461892) (lf 13825761358) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134152566636692) (lf 9150404808059149271080) (lf 134152566636692) (lf 134152566636692)) (node (lf 12544182333624451366932) (lf 8560027918612425900046) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1121531563521933528)) (node (node (lf 1400995) (lf 7600833256674315042832) (lf 1400995) (lf 1400995)) (node (lf 1126002723126591642) (lf 129756533194764) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056395) (lf 7674593222366639472676) (lf 2056395) (lf 2056395)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p35556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32cc23a87bd19a233a424282c714ae2cec5b481e3061e281a833cced10f20e0410090671eda33443ce8ceb0e1a0dd47b5488991e62222834c15704020d143868ceb0f3a3342833ccc3091628c243cccc31f8a3254126829f091e0c346768cd106ba21e455190670c3a175c3ed8a52a0cf330c7e28c95049a0ef430e85d7155d21e623c8cc31f8a325412681f307021114833887910fa244c47988471082082410580010c3e08d2833ccc304020f541e9875f1eda33ac832c15706ea3f02831c1f30ca61d8c10583d5107a245443d5053a0a64186635905f8576339a82ec0b7058a0a0a80ac2c72029416e0a7815720b140563399014a0b33f1464a8c85007a330c1ae8f6d02cd415e247831aa0ab080417283950485414e355904d19660a7c6618fc5192a07cc01c80b519ce1abc6688ce906ba1dcc41d891310a60a1414182cb07b60b041638cdb194a41461ca90228ee70a7c6618fc5192a07cc10882090ca6093467287731949413e2ed869f0efd41361578ce6a09707cc12682d1046140167e28c9505ba0b7c6528cdb049a401281fc0c5207d40c64238853206141267e28c95054207cc165827f19d202dc1778c7aa08f189411b5045827631ec23e9043839e10fa820cfd1107540fe17082989f9f1b0c31686630dd633ac3de8fcea07b195c675503b9fda20ea81cc251194940de0ab804b02f140d63388696a067017c11b503185860f7c140827f0c4a001c11b502f855a0a6a816c58702fd409637681cb0a4e03e2811c2010c6e18fc124801b0689406e6748cdb05971ab41654fdd803200841248639068912de3318fc5192a00b4020803d19c6321424b8589096d2fae0f9865706d6082a3fac853108e0a0413f8625000e08ca3f8c0b51f8a325466d81f30fe23f7413f47f190ae1fd44358beb194a21543f8884910763f1464a803919b63f1464a81f320363da430f8231070e330a80dcfc5192a3fa61268cc297d7227c41d8fc5192a00e466d901b19ca19f47f48cbb0ee60d1c5f58f692046339c8128ce304961c3432d84930d4a134c25385790e7140ae32e86a4a0470d1c7e28c95204633ac6618363190a40a60ab902780a616240bf50239f8a408c64a502599d6408e1b28cc297d70d1c7e28c950c9a195c32c8ceb19c61c3439c858919860d8c64247738cfa07f47e28c9503e62fac10882090c9a195c32c824b19d6338c35186a50ee613a41cd8071048d3fa641d8fc5192a00e40f983e31fd2084431190218652407e1c18cc2a03b0d2c661501b90763f1464a80390ca63da412d8cc2a03301cc123478380a61ae23bdc77b0b5a1e0a476c90311d9405e0e381c5005540560fb884710a608cc00382829023245440850138d5e1b12808c63f0d89403e4938904a01b18fc361500b8d5a33a2804c63f0dd51fb63f6800ca00f07141fd4ffb8cee3fea3f7c7ef0019075e0eb8116a00b0b040fa8387046208bc339805f19d20be463d50038d7a1812800c29f0d95219e48988669fff0f7c2094ffd80e616f27fdc7bd0dd53fe633b86a49fef19dc3514ff5892e12da7f9c12301b93fc603682449fdf19f46724fb583f63ed27d9c1fb1f653fb648988469fd707ec02a866d044d239e3fa884a8ffb18ac3fe88e69fd33fa4661483791e620da7f4c34919a114fe24c806f0a7e1a042684fe78d861ac435986049fcb07ec335870d0452004c1a04fe38e1a1cca7f0c8491fbf245442a4fc984c607ec16e8fdf044a18b43178fc89fbf003c00882450c6e0a627eec3df19a11fde3fb886c9fb7219c48988789fb3125c02a866d09653f5e24b80550cda12d27eac49700aa19b425b4fc59f8a3f4e3648ce69fa3244c4294fcf8f3a33b27e6c6b50d8d3f2e424891510d13f26122801905313f1e2d783a69f8b0ae4673481591b620527e1c6070b1d3f0638683429f7f0b7c14a4fbd83f6015433682249f770adc02680da9f73240c41f4fb78d7e032c14d4fb58cd61c341a1801304513ece19e833f002618c411446cd8c0e173430b46c98d9218bc3664fb183ee017c16282329f5f249c4134fad8cee1a8208fc5a71056242c468411d823a006408f4a1d8ab215742a78a1c9f570f341db83cf148d3ea61dd83d114cd3e9e6688ced090e330a7d0cfa11eb13e962ac868f1e9d3e8e02e867104653e867af86f51ec53e7e06586049f3b1c3432e873096b7031c3024b299212242c44b46a98d522ca43488b5a915723f44554b2f8baa159c30b46a98d261a3c59746a78d5218b435344f78ae217342de44e989ee13a42de4f9b8d761bb25fccbf90b793e661f583450c7e0a727cbc6bd05313e561ff8f938f321e5c3254f919ef60784286c1c10055141e28685ab0a0d1ae624b85890cd212da35bc6b90d6e18127c7c5dd03653e362ee81b49f17246c4624f898382033245fc5190a911ffe3ff88be9f0f19dc3754f858ac23e0e26385469f03131c2b085429eff1e543e346f18d760a72377c6f10c6e1bba7bec5df03690fe641788dd125d06de35f8604835b06dc2d781ac87ef0fe430183f69ef7064c0df81e09ef319743504f778386076a7bac321071d3dce2e583bd0ed13dc637b8f249edf3dc47b78bc9075e2ef27b8ca7714da0eac5324f6f87820ed45da4f6d990a068c66140bd817a030430242cb83ee0b2c1ef82809ed7055c1a04f6983e608327b3c04b01b9) (ReplayFast.packedGroup 6 0x329463d83e300be02dc14388571206212c7f4822e8907189c35c8cdb0582016465d8fc5192a07cc3398ca505ba0b9c6598c7b07c602dc1438857120621ac80e8328888312dc67343838d72336c160805919760e0c802848319660f8c22048538276036a25bc4b70d72336c160805919763f1464a81f319a20f741a8885305420a9c6598c6b05c20b7463d8ca500be0e2411b88471096244c481883b111a0a7c10790451f4e092c18e485380b232ec7e28c9506a21ae466d83dd058207cc108883b1226211c42982811eda32cc65282e1071240cc63d47f5846e001c14346b98d723f1464a82e51fd2329235cc6b905ca329235cccd105be32cc02c8cbb1f8a32541a882a105be32cc7e28c950d722fac41d8c7b12260bf43fa8ce88d733f1464a81f30412082c0168041007a195c6718c850d7233aa7ffc65b0d853fee1c3867320953f7633186ca9fa703243024fbf817e3efa7e7c67704ed03961008fdc81c3038400880e49f4f11e48214f6d85820b748248cb2973b176c2de405980b23f4a5b1c15702f1281e3189010910f16ec0d9487b8cb619f413586a280b301648268cb28ee7080483242c98cd21cca07cc6810a8501666618fc5192a33441ae80f9033e0a7c02c8ca5049a281c41d883d1226245443d82c904ee1fd4674877319da3e9c1ec875f19d62d8c355888719cd2d8e02c8fc5059209dc14f8ca5198632541268cd106ba281c41d89130fea33a43b98ced01f2067c41e891510f63e9c1ec875f19d6197438683d3070219dc4298279040207cc82f8c6b057e02d435782850c960f6c0148344910f197436147f58d5a40523b9c2c9061a0a7c6688cc31f8a32541ae8059194a0934503883d122a21ec5b180f9033e12143de83d90eb61faa164c29f19a2330c7e28c9506ba0164652824d140e20f448a887b16c62fac63d82eb04f203e40cf82c9058e33a43b98ced20ae3fec09d87f18d5e0afa3b9cfc5192a0d7424383d90eb61d7c3b18ceb19ca19747fb42c9853e33446618fc5192a0d741268a07107a245443d883b1226214c5b18beb18f60bac0f987730506405405a8ce918d604ec82b8ced1f4e0b241ec87d516d51dce7e28c9503e6330c126829f19a20d74503883b12261fd41ed883d122a21ec4238b6317d631ec17586ab0c4a1ab41188ce907020b2423786eb08f2123c33b83d919da1d8c67242c9853e33446618fc5192a0d74503883d122a21ec3de8ced1f4e1f6c1ec405999863f1464a8cd1053e08040f980590ee6096c672867d1fde415463d8cdb016e0b243f8477399863f1464a835d01f2067c14f8a07107620f4489891510a621ec3b9888705ca0ba480d488784023f1464a81f32062090c00d806d0c721a0c1a28c7b19d20f6c05b86ad059a0a1a02cccc31f8a3254668835d053e07cc1258301140e20ec489885300b21a0c81e8ce918f620fe35682cd016e0a0a02cc0f9033e3344125829f19863f1464a835d140e20f448a887b0ee620ec489881710a60c04186820103e6092400d805900da31ec05b883f19b6221c1668ce9173a0f6c14286ab1ed92e767e28201068a11bc19e870d0f7a0dfc8348cec910f02dc7e28c9503e609fc14183db0d561ab4236902519d120fe05b841505922e723b9ccc31f8a32541ae8381072a0f4c23d8cda81f308043b98ca501f201b41738fcf209a32cc14f8cc31f8a3254668835d140e20fc4818887207a09241ca8cdb08f63ffa81ec06d20623f3c6618fc5192a0d74503884111e6209441d891310a618e431d823b0d0633a4356905b04023f1464a81f3068a0f6c14280b1001602d40158c6b00964162818cfcf19863f1464a835d140e20ec4898853040209141208683072a406a7f7c2e70cfa09ac7f84fcf998608047e28c950496096c7f7824481f3414c8268cb318f603e416082c9059a336c6748cd11edb3f3c67340f9a09a32cc05b8773194a414c14f8cc304023f1464a81f319a20d747b68b9d05ca0e54503883b1226214c40b828304fe1ab41ed8ce90d061bb482a82490a4e0c3402c80f9039611b2503cfc5192a07cc5034b9d853e3f1464a81f317393db66618fc5192a33443b98ca5209a32cc14f81f30496096c672867d20aa2e7666d87f187be09fc42989130fe241823b9d04d19660a7c6618fc5192a09345b1877318f62e745f5c05f058a07cc5f582330c3e1894105904120b92fae0f988471092244c48a883b10aa082c310905c96c73f1464a824d053e07cc66d838719a20d7481889131076281e5f5820919d612dc673487996ca2d8c1978b668ee7330c7e28c95049a08ac829904d196621e45038f6d19d23fec67682eb20a60a7c6618fc5192a33447d3835d20c6339433b86eb20be3f1464a8cc3053e33441ae906319ca0bac829904d040231ac15f80390cb61dcc41e891510f60f543ad875f0d4633ac187870d0c96007c012899f08d2045a7fdc2eb1ff61ef413b86eb20ae18b409d86c3057d3db66618fc5192a093414f81f30d5a0b1c33990150462244c424883b122a215414180030ee62e761ae8cd0940f0bac43c822b20a63f141c09067140e2e746748ffb0f7a09dc377810520ad2e766618fc5192a09348268cb3053e1ab41639015122620ec5ce8a57090a33425ceccc31f8a32540f983af076a3db41058b9d06ea40f2503c87919863f1464a824d209a)) (q (ReplayFast.packedGroup 6 0x44be081912d8386117c0ee512ba1161da2894c0430149449e23490a2a24b197439891238c721a8a65dc753197544862dd81b0a23f131c2de511d86ce0dbc70d511b893a141288cc4ef0b79445e2f98616a1d3027c0c68f8c915343a445448b591ba22d2849c5c12125445646589209fd33fa44575113832206ca07dc0fb01fe00aa888c5b90a15443e1d087a0a21b1fac30c510b8eca44264838919923624643cf5107865e0de2882c9070ec9440e0ba90ae96532ca4246507383f641ca880c15f036143fe449848ca1fb171c34a876ca1f7242c45449258eda2414493860b124a1eba435c90310d543e63c7860b085e1d143d750f78e9a1e0287ac5770b7943ce1dd90f18e821db2877c49f09c943b6234884aa1ab22dc452457f8ad615fa413d0d5104d138e25d84e2a1d71c1c48490e9921623e2873c1fb06f543963a4877ca1bf0dec86f837c8ff3003446d87f8a193117486450e384be3272870c56b02be160286fc0510449437628290db8b7206ba86cc1071f01232e46e88caa1af176430c4cab80de046a64dccf11936094465548b7924e22da868c60b0e7e434286ac92711e940ce0ff9032a1a710e486150d18db21c143d990cfa06223d247dc8fd11f543362d785bb0ef9432e348876ca1930cbc65250c788c631aa862c18d03b206d40d880fb02d6425a432c89d10c9430e1168392a18324b4431c8fd10c5163e2b8858ea17f1da41d0c3a11231225680a8894a17b42643b450bb833242e60e181e0a16f1a3c2714855888a1f9c42a43a19236241a1cfc39f0b760e8285ac787213b15ac2e18717213942ce3c68719216310243d050af832242b62e981b0a15717d42fb83faa15315ac38b8580a14f117442a50a58a720472851c5f72081428622e9020a13f027c7c6509d8b02426e46588dd12421e7a84ccf8b120d425e04880890055425638d876890e30f9c438888192362202849c56b093e15f2848c7872039423e02180de90df249c437508d8dc24222807d00f10dd422e8188904919b249c46685a6a1131d3c3a9864a9137227444d5087925a22f647e88bca10b1c643b44f758e820ec47ba50838d1e3d6a840c7c520ff16ec0ed507d88c63dda2c7c1750b1d41ee2e3868f0ed9411e305843d208d41e633e86a4a0ef02f401550758e9a1df2839c661044541c6227907100c6077a838c44f208621b40df802aa0df11247bb4fc38ae23f0a836c1c103b121ce4858872a0d71d2c3a3864a9127224c492506988ae419e3e2860303b541963c987910c95038e01080e2a0c715d43c88710a0c31e5423187caa0bf12e42de48ed91da1a5a82dc5710b1d162e2b8858aa0b3055c19e40af832e132c2de40ad815a003c05750578dc21b9432547258e4a1cac3255053865e0fda826c78d080e1e82825c3211d7941262ef81b0a08f1b643d85045875e0e3a821c44f208306640ed503d8bbe32ca7b6c1c101f6076243bc89d10ed23167b688c4a0671ad414c5031924e2492812c74d0332408619783a2a03f182c3a284230f5d4076305874508761eba808c5d10c0e404280dc7450846321280cc4c70a15405648d8918918f231c3d0890b123940463f48618a0171394802c8c51fd3246c4534fdd8bbe338a7e6c90b118d3f2e22d81991eed321630587870fa632143d78fa792323db648d892899d71e543a487e508961f12674c5d70f8a17d430c4ce3831a06c265dc6770f8532ce0c881b0905f23744174893924e224a652c1910eaa0e8a642c7d318f71e1c3d04c6b831a3dda446c72d111717443be486d8382076a106c041041921a628c8f80908f0214423891310011a1e34386850b79216635d86ea90ab1e54425c7550f891fd60fe86872031056e31f864302b60d0a35cc0bf01b512de433883a8907196c35144418cba1a8a143c65b0d8d081e35c8cdb0582016465d8fc5192a07cc1038ceb06b2195c384828707c632cc17082dd05c631ec6528ce900be0e243398237108e21244898915107621a419580051fd2083a143c0591976081c67587091f8a32541ac86b919b60b040f98441196612dc65282e7090631ec05b828710ae240c4359020896f110465980591976081c67587091f8a32541ac86b919b60b040f98389065221b4479884d10b212dc63d82ef19d21ab433987f4896f02dc02f9047050d110602c8cbb040e33ac3848fc5192a0d6435c8cdb058207cc17082dd05c631ec6528ce90712017c33983291f9608da103c4b708821934673820707070abc7e64207896e110435c8cdb0582016465d8fc5192a32cc1f1838318f60b9c652884b0712215c481820690971ae466d805919760f8c160904919a1081e311861f03e6212c4358231040e0ca21c1c6b919b6016465d8cb307c622346748fc5192a12dc220865319ca339c16081f301ce02dc17f828710f6215c42a8777120624546618ced1096222c3d58382911b12dc220861f0d72336c160805919763f1464a81f305c60ba41778cb3194a31ec1f1838900be02dc11b8fe1050d12de35c8cdb0582016465d8fc5192a07cc3558625090632941c484b719d20b8c1778cb318f6339c1f1805f016e198c11b8849122a2154800827e896f1aac3568cb319ce0abc7ee448385ba0ba48058cb288831ae466d80591976110480f86b919b60b0402c8cbb1f8a32540f9848319d20b8c17482ef1966) (ReplayFast.packedGroup 6 0x45a62e09168a4471b643d952218db21c1290fc0c5005548763458706a43717cc30a52198f1e10cc3d75217817e0a62894c067225148560248ff4a427126c30252118cd61cc2907c5ab0a8142c638f90b0a41b115437387c8a41710cc8c35209a0ca1f0a903c5af0b5a11148105205809a08a2901c4550f8943963f290e4a1631e348585201865e47fe3ca83faa3fb0f44348876ea3f71a7c3c051f98dc61b7c32551f7805647d60e0810b03b147ce49381aca3e313442de51ef8bb206c28f6c6db0e0547ae48b879e916715f44598524a3d322d449751e78afa42643b2490f8f1a233a406c80d121d47960c490910e8a169c49551e38cba3de48f0c6390e65477e33484ae9107220c49151dd8fc643928edc18f015147663ca87caa3af19ec7bc51d5898e15028e9c1910369474634883c70edd473e2f48522a39b235c87d90d2a33b467429051cb85f23e6a8e4c0a30359471e04f81aca38b144446748878b5a221a8e1c4bb21a10406080802aa2930784087c109021e00aa28ac69521e5144e28a85132291470604e81aca37f1d243e151bd813a06d219dc33b0e21436e2d590daa3771d148ab51b98d36192a7cec3791f3a0dfa8dbc5bb036946d60c681b4a36740c445b87870dae1eb42d08530a3631b3c3e551af893a1c4c2c551ad88d2076a8d5c8bd125a1eca805c49f201615fa8d4d0bd0b01469e84d857ca34b14ac84387aca34702ec06f51a18baa185a8cfc523233b17a43cf519b8e2615f28ccc1650e3e16028cbc1990eaa11a41d151958092029a8c9c75508d21f2a8c1c7db0f0e1cfc8c1519188c646328c7c01b02f146363ca87c4a31715e424f91711e99462645e882ca1c31c4c87051878db21ec28c2c7870f59460e36b87aca303012c06d517f88ca450a8bec75106661c42489c5cd122545ee3cc903ea2f31e1c39f87aca2ef0fd43025175a03a422c7b947fb8ad6142c28384b9093a1fec7c5857ca2e719747bc86390e61401627290050af9446e2e2856b030a18343a08f73120a241c4668f8b0972446c2be47ff8ffe248235bc04301be0064053453d8d6e14f428d50f1877a43c28b8c0490961242e0cd890aa2df03f4434516d83ba16ec30187caa2d7421c2955169893e15fc29088b3916623228b3c1a1198d45964378f74a2c714c484387b0a2c314ac37e915f8ffe23fa7f4c4db1fd214828aec4bb216d456e0c9802aa2b31cfc8abc7870f5d45560ec81c308dd454e345877ea2a319a4259473ba13215f239ac73b0c621cd28a7c6531ed145362c9914b9fb20dfa8a4c7f911a5451e3c787ae80b301647e2837aa28b197c259514384720e9a869d0d30ec9450634784e4a23b01543368228a1a7168426d50d18a2214aa85ac32f073d41c62db877ea0bb162c82d81770965411e02984b2a05f1b6421c87b29f7f08e41cf4fa98dae14aa7d1c787208d3e663a6877e924f0114024858c9237066c48ac0690b79244e30386149217065401549098a9e148429588b71159240e3ea90d09203066483848fd8e8a434a479c7d5216923c60f18a3091cb08047cc48e386da4472106c659041923861568fbe91bf07fc81748dd83ea417246dc3cd1f51227612b8fa2845f07d4117432b83f20caa194c1f906510cb60fc832c864f07e4193423383ea08ca11bc1f5046d08c60fa8230850707dc141427f83ee09fa142c1f705090a060fb8280894f124c253420b83e6082a108c1f3042114b6304852c8b0315ac2c0457d8ad615f23d7c60b0f5d074630681d08f63182c3d847ad8c161eb23dac60b0f6914c630485308a571824295452f8c1214ba107c1f3041d08260f982089107227444145ef91ba17ba406c8dd10191fce48187f29047240c411480592062012468c91511a11fbe48a87ee91b3245448048a1922a2282442c9151109208648a8820907b245441e40b991fa02e2459c8fd1165214647e88508b4f242c2d348d792162422451c91b114522be48d88ae90bf246c42f48cf924e233a43fc92710fd2186493886091232244478483991b620e240ec8db1039202646d8808911f23cc447487d91e621f2412c8f31049235648988d48fdb244c3f648179226205a315c8e30c55235646f862a91a7239431548d191c218aa2f7c8d90bdd233e46a85ee9147235c2f745a791a2169a406c8d30b4d1fee46785a6898b228c26240b9901a02e2006c7fb00191fce3f9800ca27f19c411ac1f5046944f61f582970c7e0a540108342a27706340ed47b38c161eca7b9c7411ee543de2ef90f6a0b3080482c483f83ee20fa81fc1ff207d3fc60fe8ff09f8308047e04fb586e63ed27f2c3731fc93e5e0ff8f968de307fc378422983f608a2113c1fb044d12be24b84ae896b125c25a47118aea1c420aec57702b9088e0fd8222844b07ec112422183f60882123c1fd048d09260fe8248852b07fc14a424583fa0912121c1fd048509060fe82408b2715c42c9458d8ae216322c8c5710b21146e24d851a8963125c25844b3892e12ca268c49909a10a760ff829c852f07fc14b429b83fe0a6a14cc1ff053132567e28c94868708041a1434584020d121a0c20106810cf6100833c867f080419f4f6b84023daa89cc1911ef942ee22d90baa0c71d3c8314fef83fa3fba7dbc1ff1f6d3f261558fc8a26f175430c51358bae1862899c4c90b7944c626385630a15))) (q (q (ReplayFast.packedGroup 6 0x426e84d8580a737157438153998c0e16329cbc23908b20e9a9cac58909694e4e3e9901ea72311848c651b98d3246e298cc0c50d764c623fec5cb0ffa43c29c7c00f0032037a9c6c04f271719947fa538988e608e41d25387801e004409053858cfa098c3308225001e09129c1c27104494dd614a829700224dd215ac0bf05694e0610081ff07fd4dfe360864a913b07d444e44b7896e0cb29bec32f08e944a60a29128a6f7019c0525379828e036a9bbc66104494b9602692e4a6eb18bc1125373817e0a529b8c66126df013411242818d5a0a029b6c67d04854d5e01c9356a6d719841399369808e08929a9c26d26a54d9e421880901054d9604293639012210a363c6370d8d4d860f28a86a6bf09d418e535d95e22bf42178b1ca6b713fc0545359807202cc9abd24f04214d5633e824697af2f5c5ac4bc3886a2f0a9a9c67d26a3019c123534f86e20ffa9a6d0fb09c54d2e3418242a4571ab4163922aa69301b41205347808a02a29a2c0f314514d0e0338244a683019c120533f8cfa091299ec12500b6020a99dd33b166210dc5c0533b887a10e45915339a0764cc25a3c429084610745a3524fa49e03525a7c43b085e2d3a99bc1cf01e94ca602e932897af10b45eb53358d060912999c05d04694cc602f82d326514cbe033802aa65b2d9c5b5843516414cae0d38082a65319cc1195327818a1bc2992c6831fe14c8e01c820899bb177c3c04c9386be0d8c71b438d871a096c12c8cdc871b38ec12f8c9287170e342d2838aa6430dec2c48378a63f03141798298a63b00cc7b4531b89ea3f6298cc2f90531375698c8dd506d2383a98cc35306a2371298bc4531ee94c563f4814b0c394c4e36e87b0a6231cfc3ea87aca61f1c341a04f798c721c8c7bc52038c824afc90186e8a58b010c09c92c4a61b197433b86bb1ef21c8c3254e15a61a0d8c1a68e14a61b38941ab8eb6a6171abc36140ab80ca06a40554f45893e15647a24f8982163e228acc7cf22b14c2627c865f009212d2459c5c111654c1e32d86630ef14c160aa80c30055482e3c7920aa60701b495b53018332113c0ef51cd8b8e1a3c8e64fa98dae3ea43a291aaa5ff174c0488173035d4bf634d877ea5f7012432f84f909650ace35a866705661b1a97cc68f12f94bde11684391cad4a7639f929c9cb70b8c14c4ca7994e388c7008253192d329e72d824d04b2329a72dccc5049e396a97ac69115512dce3478b728157011405552f386fe4bc60ab8344a5df073c3544e0b9a9e38cc1518e9e9a6334c415282a71c1534c669882a11a3d4bb6128820aa5d704ec0a48542a5cf0044010817a8ea7003c00d817a8dc31d4c12182470dc24b9a755ceab0542391a974cf0b1d420a946ac52e7803a007c84452e58cce08925dacbb50d222db2971c66b04454b8606989d6a5bf01341104e918af63a4296ec2e325b71aec14b52d9812e022c01552d784de088296ac02102fd4b4e2c5817ea5a3199c11152cf809605fa966c6070b9a18628bdc1c307f60fdc8bd81dca597014c01551478e7e451a964c111021600aa963c04f258b02ec06e52c38d164a22960c05100aa163295fc63b0c821bb295ec635002a191c0bc873320b54aee33b86a1257318bc37652b784921d4c34187caa56b23ec38145e38bc614aa959c5e90a554ac60ef86010b721522957c8d720f54ab63c385cd0c0e18643e686cd0a9614448c18929115e405429091af0f3d47a628886d70a4647a43d652ab8e1a4aa63318732a54f173430392a38b164a8c82d52a5a0b6162c0ab92a380a605e2950c5f50bee0ff294fc7cf0f0e4a763b4908b0f594a6e00780dca53316e40cb8543252f146401552958c6e1a828b5c43922d54a4e025804f0b1945ae36e84bb0a2245ac3da40fba50a03ec286d28503be07740cb850ca52342243e4528f8176046a846c7c5211a1f1a946c631067d4a2e0e181dca51316bc2dc8508a50f045458a5285837e064c0ed52838e8a0e3a940c355071d21c60dd84090f1a21c293fc44903b949f63b483a10f4d49ee40488eea4f31444297527785120fda93ac7db1e8149ce0e28340a4e31c3c1a0515b832e456a7d4c5590a2212ec7d44f7582060772438c321085a21c47ba526f8aca186a83fc7e720fd49b60c38185151949ae3a0873f15e92f865f086db176149a6229810303bd41fe83f86190b5a16bc834480d901a1db2933c5d50ace142a83fc5f70bea115c83f84570f89499622981dea4c717542b3861ca4c31e343d1525f822a07727bac1891ee94976190842d24b7102475e48b3893e22ca7bac42d1ee949662f78920a4af14448b052558242159408b52538e8248c2928c7930f95493e7dc8812a49b16bc30c50b38e3242ca925c0510cd608a2924c0531fe913ee845876c89d713ec27585bca48f19ec33c85bc94c7298c2a14b438ab2402a531c2fd0a8128365068a6303c62d0a84cd0990b01491636c8702a473299491c8b44a487127c2bf4f33893e3cca920c307053148fe38c923d8f0e44ac3d7523b87f63e5c1fb523983c6283a91bcfcd123a1e9215ac2b5206548d614483fca46721dc49852318b8642fe38b91a88ffb422c87c400d8ffa018400650b3a17e42ca917c0a303223e32916d2150a0548ae7e882828303111419790aa82fb0604009817ca4531c5c3b452278022029a912c5d720e9) (ReplayFast.packedGroup 6 0x19d40b3882109890fa6a27840b04f60fa2a27c78d289d51462d68fc6a847112c2484883a8463aa21f4c88307d1451e21a9146a89f102c3d1544d88964632a25c26900ce02a2a24d0150e2e1e7aa23c66b0e6551163319251a616494436154438f2a3e7c1fe514da0b6173c8a6544183f60de2a1fc21706fd50f649381aea877103438c942728070e843b3489988321b6c246870511f622629ecc71728052f16210841b17892d1e5a393d916a950e620687190f4150de24688950f4d50d636d94312867457c38154318db649e2a17c00f0022045aa16c5d50ac24062a15d0eb0ed950a63ab84cd09ed509e38c87a6a84b116485a53f78b960f3c3b648ff916a23fa762c51109764fda750d21d04ed2eee38c871717753a267448ea11d8a0f847854e89a84a3a7c1ee8e88a84b0f8c1ef8ebea8473a5c3b08eaea84312642b985bc8e77170c39d541f8906196c363541d85d20b943e5541b85be0b741d35419866a0572a0bc5a90b6a06ba0aec18b02b950562d485b5036144862d69120a82708040fe83a49ddb3c0c6f2857b1dd94f6620d93d8a823142c282940f8cbe3fd2a06c043015142562e19094910324a444083e6a81715ac45154099306261401552f592d2259c01547f78d1e4bd2315c7f70c551d9e3b385990edd501e2ac868f20151ece36b87b3280b421c93c54038b861a3c24f873b8e761dba487c1bb121d46f60c891bca587170c38b857d0ede1274961514388ce1d540c89142a8030dfc1bc870d06894ffe0c7808d035d4ff68678702a7f7107420393eea49b07740ef85f724994fe639f8429190944ae38b85c30e7e10a49f79159090a44aa9fbc73f0f1e1b5c8d253f5880a12329f4d3e90f4d4fce347855927e3144425d9160a7df1cfc38b8c84a7db17542b08616a7d7127c85e53e98ab2247c47d93e78d1e1c1a9f2c1df03ba16bc2fb8616a7c7107420b8af4a7c3066423281dea7bf1c5c24f904d222a15f29eec6d70a9e1c0a9edc5650c2e16ac2d785430c020762526c6910d1e29329ecc417083a2d3294fc73f253d2d0e2e08b42a3671f448d951fd8b9647f2805c5c120154d7e0a5935e969f108c5a746e18eaa1b82817c745205d4f5e0c981d8a5db194c9764c9386ce324a900c45d24013e8e3e88fa2a1e3172c87844c5892a1312478c1e711e14f463eb93d0a72b19a49ca53938f0e4e4a894c26922514f5633b84829cb71aec72d4f898a323e2296bc04725ad48963f49224a3bb175c8ee51ad833246b28ccc5c5233108360f9820c91c307fc47053d3831a41ba9ccc5cd2731492e1bb924aa7a31e3c20e93c2a79306448f753c38e7e1eba94bc5470a8a133c94b53bf91f61c1a85ec717217a15f229ec605018e14f2850c755214124262888908a76f0dfc1bc870d0e61480e0e181d8a3d306340da8f6d212d36fe2b984990bbe1d242de49b9880e49824dac497093218ec31985cf136926864d089b906c20dac71249b99da63cb41b28e3293433bfc725835d1e59266e31d86330d45231e38f88c70b01265648c8928927b153c8f44119892e1914319899b132a046439887330b9a181c9e1858c823326544cd8641004a18ec00f81cb127a04644c487db134224ec4c080eb1b821f9c4c686e90dae36fa49ec99b132a26e44cd8989134224f24dcc497093218ec31985d50ac2140c28286a301464eda4d0c497276a1c5c4c2493d933618cc31d86a10fb6125c9da899527923d8c7ac8f4b0fce1a3c9d1893d13721e1c0f1815f0f3e253c8f78917032240c484889a0932b266c9e489950fce420c7229202a76b1734303858aa40718ec32086e90c661a849da898d13021b5c7ab50838936190424c863b0aca4efc2a14e45892e126431d86330baa159c4dac5030a0a028435149958c8a18ec31992cd24c61cc435089951c8a26d44db87170fb63d8a722c49f13761f6c8414995892e3d347a387db136e0c4c349899493374f243f485d72022187430c85f51c8a1b3c8df899b24c6159490153cf893e3572901c98d0fa2125c90193a31e99480e36b898093371b3c9e4849b0932009400f81cb131a1b6436b87d12406257418181170a92266a901c025002e03746b880d3127539163f485d71c8a18642fa861d2792005c32080250c7618cc9e792030ac2159406e93d1131a33ac9e386e7053a1a9418682711a6225729e8c6410c761ea437582ed0921480e320863b24061ba29e7c7e90bae18642fa91bf279226349e6c7d11ec139163f485d70c3217d430e86410c764edc93185651302480c37493b70c7618cc72293cb86261a92722d3b7002e18ec319801f0f021d3418983110616052c4ac8225048e4ee464dcc9b1c8a097c12e8e26a793190431986c2a78f1d243f28cdca78b125c32286330ba616342c581750e654f0e0ba93b6937326d44dc88f3136d480e31d87490fca480a9e0c5df21c906a60d485bca77f041c3758540a77b1bac2a453bb84de0892901d2030f854ee636d86d7133939166788e7b049e39129dbc94903c624ea9dad2f913114ece2ee8508a7634a247c64e0ba57e46fa698cd311c150fbe1f78604a7531d549d453af84e2437a9b8c27126e14eb62e8858ca757177c2b984990e9a4ea60c885bca74f09c43bd53a584520c3411353a39372127c4de48df817e237a9d0c21306f54e7e4548706a73b4c2c36186b10f85)) (q (ReplayFast.packedGroup 6 0x531622c9276a7d74fac4ef52938e8252ec83d8717161d437686e8af0924f01b408b44ab8a4253143cf40578956249c94992c100ad470e2a691c2aa03415ca6854f984721d5423383a6a7e31a3c9f8543b83ca28aa9f4cb290ecd4bfe2b386cca2bf176430b4f798e0a457c2984ee58eaa06448ec85358a6a16f2628d3e918a23b940f389d315b6181c59794f915bd0b262c682c920b5314677284790eb618349f481e703ca28ac4e986cd0c0e2cbca5e85650a962b7c3ca8ae10b8e1a3c28884bb22c21b3c36d8ac708c253448ec8ad90b761cf41db842103124bfc4068f7918a1473e06991cf0ff150de3d185e90a414fa677281e703ca103438c83c30d9a4fa4a1d8567286e2752a1dc40d0e320f0ca1d868f15da50de2109436a7d31b341e193e90ace26fca1d8691245e27329f4c5cd078650ec34787f713b646f451950bf8a7e16f226dc68f0b8e235c26d85a120f53b96772875b0e6a2b8c1e187192a053b96772875b0e6a170c0f28717225642fc56d8ae714564f7ca24840715be241c62694bb2a022b6285fc75b0e6a5412772d0bf1dca2c3c571871927d13b9685f8ee503ca28ac519871b27d310349f44ee5a17e1d6c39a87171dca53cc56f4ee5a2561c5c0f385c30786103477290d321b94fae2e189db27d62752772c5d907861c5ca7b845d2a0e1fdc8a191bd1dca10944e85507878650eaa7bcb1313c620848de8ab0a9e715642b650dda7b22bb285fd0bf21ba079451b50dda17e1c5c0f381e5137e28ac2b383c329ea50ec490868b0d22232c51294f30142127428350bfa17e2b8c1e1840d21ba53d4917892315e2226c210848ca1bb0f0ca7b8aaca17f17743ad87350b861c5c0f3912b2a0a274c5738567165e027c2f8950115b21d041db90bf217a057c24e90dcaa0317740c8922f0eaa447ca8055058e2e0f0ca81c40d1dad54065508ae1079a153c89954ff85124a8252ec3b707860f3c52e54fd878e146aa7dc41b08422ecaa7cc68f29ba26e2a3dc68f28f553de348943a978710ec5e151338d2244ca2b6c49f0d1e15b2a7ac40d284d53ce2e1857ca26743ac3b740f181e2181235cc75722650ac615886b8a9e30eeca1554ef8eaa11748ec54ed879a101c44a904ca7eb3d0c8f3c665095d15b62e3856c912b225424650d38e8249f2464c4c70ac6504245ac89327e91fe620787a28d1b201441a45958b86479a2b7c5d50ac218522b6c57d11923e2c455890721a5146e348876681e31e54a2183fd0d7e146a077c54f0a2218340dd878d209a47ac48b8921123a16542ce859f0ada15bc45b94b3116a235c3b2852d0daa1b4429085230d1a03bc07888d300761fe2a75c42922b153a619793a0a9cf108478554e5a7b21c5c24293e8a9c712ec7f454e191ee4e6aa6fc8f70e0d53762ac93bea9b71a3c87853eb8e824faaa6cc5cd1f85535e2ea84c70ac214128cfc8af202a467aa6ac55d2869534e11c9424a45b034c6b851af8ac2131c2ea922d2859136e46b90fb0ede46bc26d54d18eaa119c3e554cf893a012439d868b2859533677a8dc91de1532e2ce88a2a363180c8d854c9914620a2a63c51123d5531624e94c38e264ed248cc5ed123222e2a60c5650d9952fe0b288c6a97b1fac96654bb8e820edc3b454b98a22502aa5bc89d00ba211a3d0c7170f414df61ff937d07f90fa63c683e8a96b153c0799430a313153c07981d1231250c2a59c511116e233c2ce90d0a96318d43238732a3c318b48f054af9dae0da47144dd59baa386c75983571bbd52b631986450e6552ae2fc8548a9534a240d754718c5a51c2a53c63b0c8a1d64a1054a58c6618ec35054a3a48e1a829dec63b0932190424d93bca94318d431e86a2a353170c8d4549f84de5192a4ec191074d51263c69448a9370abc364549980c6045a8e8c3a7073e1d441a149c794a201fc4e350998e36059484c91d0a92f18bc31b86a2a92b014411354938d2250aaa48c4ff0d4d514e0289452a91f084c1bf52f3a5e60deaa46c0bb022d522e0ab8342a9131564a1554878e7e4f0c34884faa90b1a3c48154838482090c03886869ef345147bc93b4a90317347e19151273151fe76f81cf1b39518627a89270965459e065829c96fb51848b34a6b94d60f441de8b7ca8471f9ca11547d8d221c1aa3dc69117154efe9df891ea8f351cc33286050f321b0a5b9c69116e545162799144a8ef055c1fd5467a8ce4272a3ac5c32151120e32d9471090551ce33286b30d8551c631b86c29ef319747bc873294d729441dd8a6aa8df16b42d783a2a5534034954546d80c60292a2bc78728ad51ae3f3884b88a2212aa34c62f0c7e1cc2a33c78d0f0e2e0aa32c66b056e4dbaa31cef91c4a097466354618346069c643545f834637aaa2ec2b90d9106561cf83a7032a0d0aa2dc23d074d38563348de1809e3fd26e4d00d07210e6670a8de11b920d2c6ec439787320e5c2de54598eaa1f228f5c78d121e47aaa2bc99522b1515615d86c8a88f1c34a23500d8c6240328b3d1671bc137966f281a11999243e306890ea8a7199c114523fa2121da2080c0fd02013dfe14583fc8ceb19ac113462b8e7e48fa1c8c6630e6102e61c78393065a19d4315400d831210540e783fb07fa0c7c13c8391017219d400648218d2a127c39d4113822600aa262c44b1efd01862b585810afa23340a884a500c2) (q (ReplayFast.packedGroup 6 0x33966728e3d049e39ca83bc5b5031e41da895c6d7235643421fcc3f903a1446e0d681b50b7250440298504924b1e3c49250f38d2243ca883c6d7160943f600a802702f1164e82d85930b9e3f625b8cb7114960f1c5304b7187920f445b850dd80a205fa861c5d9237942a60299394a143152c3665099876e0f3c5164fc3893e2bc26f9c5ab0a8531462d691b6978b16348a8905a9773106c2148b00924b1cfc4924bb780a20882522c3c3079a0f3c522497782d64bb24b9c42108522bd24b7c20103fa0ea23fdc42917891da619794c48dab08040ff83f6801b018400689730daa1c5c3b494f312ed1da638b8aeb013e159c2e1856b0bb218340c487410ff625bc345876892ef0184581497392e6225c36ac6d500c22c1a4b9c00d00c2064484f8b0292df027c3b2868b213e16e493348d38976153426e400d801a018451846d58d9a159c03086d50b8e2c0a36ac061001a1b5241cc6070b9a05d48f994808dab1b342a585670aca25dc091897312de2c0c582868f0a2212eca6e91611fd21e7c36a86d109421e24469883903e125de2e687130e323f0c9da849d18a205d45db8977177131465398a7512ef171c347851129c51dbe0c8909e8ed31654482849d119a12e4282473b831210dc861456d8cca198c2c544a5809605ea006c0610eb625dc58387170ada498c59787eb0be217d42fb876915ee00341de83c915d6480456e400d833e1c5c2b685670baa172c3ad800d15ba1cd40be8165213237cc553854f01422c1446494cf29ad003657b87170ada159c2ea800d0d161a4455380a12236142c57585b9214100361a3896f12e61c5c2b585cb030a1d6c306876f0e762414483890d094a128c4378f8b202a42a43cf81610bda17a43c5878924022bac3a0880d0172003428f94cc8ed31c5c2b685d50ad6172c3c6944923d642743cf89070a22068c49091fd0ed22c144658aa70e7a447c05092c292f71e1c39f910a92ef01842e581850eb6183436694bd0a96159c2b28b03160a1a3c28884bb29ba458436786db159a3fa424e93b50e261e7c2f28785101a5344575456d8ada1564581456d8ada2c0a406c5cb077a1d0440649439256235c3b248c5a2b22314a3a48878e4e45f243bc063005501860f281e708f21d6c03087a910ee26fc2ec912b13be181c886487780c253ac495887311ae24a480a8f8b0f0e1cfc3d481e518a211e43ad94bd10ee1764443815f28ea1fe4560894315e20edc0c48977061e2ab24bbcaf111fa0c145694943832246f484f8aad21fa2c3a443c5d929d624ac46b873f238232cc93e8887126b170c9144887a4fa53ac4958873125240543c38af1155a062447e87f915a60c145604877a9d624a480a8a370e2e441c8268a2e80c3079c628894300c2221c4ea8741076e21dc0af81752462277a43bc9d50312108430689d5076e1d0449a8939068e44cc9f589df239215ac2e1871724622734a5d90bd247e53b43488876910f01842ec894318a2221c0af817102ea4f6495783b715e22bb444bc71729e5221e44b80610bb211e43ad81cb238225dc9318b2f0ace027c9ff85f30c0e221c86d92670a0a504432f8011009e05343f586a30cee47548ec8461024125de4a1806118a2470493e889707b60d1c30693df0fee4abc86e842103121d049f4897712f62c3c2b585c30e2e4a4c85e923f10ef203448884a30f161e2443b80b902a20e3a9f4c5c729114f7e0309481268b02440d6489780c217644a18c51112e057c0b88175268a4f662b3809f282216e484f5345a55e0edc5788ae915da170c9ef52afa1ba1d049188b0f0b8e1a3ca4448979286018488a85d908f21d6c0e591c12266225c9318b2f0ace027c9ff85f30bea221c86d92670a0a504432f8011009e05343f586a30cee47543e582eb0241225e93e87f7112e101c57e93d915f149f61e683b71545225e9f4848d21ba1c5c44b8741255e2c3a899c5d90d9a181c9cc905b0cd251840d651158836108457445158b861c5ca5d839387424132077c5c70a2901864a181e518a228ec516818908420edc3a081e503ce26fc1a3860d01de445451b85c30e2e4f6491f927d297628cc2f6840f120a241c5978a271f5e21bc7c5940703a20e4c1c7934500c1445636685cd0c0e152c2b3950b1466136c47c494383ce31444a191030bb232cc0af913313c6277c864871728ea44544eb51338bb2474c0c89103213e02748998b1d15621c5c1e694f6a26717648e9809d0322427c881875b219244cc35387f715fa2ab420383cd1da1250e0f281e718a228ec4df875501de0cbc22e91d90d9e250c3668a3727e242ac59753f1a9ca28ca4a1c54b0ace159451993f1146903be4a38943145e106c20389b91242247c49188cb11f6226c24683cd144a542c3668a370b861c5c9ef80ef0afa28cc51a849d0142535aa85c54b0ace1c1c3478a32a83300cc10752ed838a506281dd2ed207644faa84c0972a0f05c40d655058be63e02a7fc7172099445688a904ca80f1184a7f5389a7120e8a917c653042144ce2ec91d31966057c38b94751f9a247482680770b86501c57c922f013e2a944eb855d22654fe62dc81b4a2670f3489950fd879a43f2311c28b07fd0cb619686230421441ea75892b11ae24a47c5873f0b861c5ca3a876927f252ec0af83cd081e28b48838a2704262892a81c6590421) (ReplayFast.packedGroup 6 0x1a68dcd1b1c7e0adc6b14d1b85760ae468d48dd9fda3f447d8862511b95616ac28dff04ae3392ac2c20304ba3392ac1c5d70c3917fe23581150f9617fc30185490b720782195c34f065556060518f8caaff062c0b5904897fb4484628815f00ee402a5f6cbfd02622fb2abec191074e06d40d8957b80ce4d1a8b2c18d03b1166e3c683c30e8250e485989170b364592063c0c702352d7e38c871f16bd55e631f834497bb063c48a46c78c5a1b1a5ddcbbb17ba1c7c5de44d189da01a426854198cae506283bc18b20ed409622d9024aaef105c2464679a14e537496d87c289d319e492384e9096a17443534b9d8d4a1a8c3a68b9caaeb3cacab9cf711e3952be08293009cdf3b6471c824d1cdd3ca600983449e4f3ca43b1875f1e4d3ca679887611e51371612c82531bf9238e6e288e3295d55c676b835b1bbd383e1b58e0e86ab0d54714435986b20d3c1b28e1086b3386c1ac8eb2aadf324c4718ed6aadb09c48394f7f8056405c7bf556b8ab6401624f9004a783337432e93c09fb7177c3a4818d0fc6435c2f885f50bee16f48df853f03b10cae1eb8fdb06552286018864f09ae15ec25388a10d2d480e0c69202aad31b5c2ab8787273623d4ab3c8b72062434686885a10f5955963a683a2aac706441d1556190e624ac8ac555f888a0cbc1fb82dd2169557681e91392ab701140bf55598db24ff2aabc3bd20f555562d68618a60b0664226913b03be4c1417385ad074d544ea8981deaaa7177c0c8874d244a1fa49e490d710d6337489c87730be213ac32e9247074a09b435246e58fca1f2487287c50f021b9432e9064aaa317d486b48818642220487c51878f0e461aaa7d0ed2a9b180c8d6453d8a7a1f2aa8ac5d919575454a5e45378bb206643aa8469235a449ca5e886d0bfa185c2de8537195540863a69020aa83108c3e991bb2a8224a2aa5c073048955264949547a02a1d42aa2c40d0756123245ac8b521f1550e0c7808d1f19224e44990f8aa834054a9a537f8cb61dea53dc7870fa21eb2492c433124912de3108629096e084250fc2f30cfa3fc24fcc5730aea17e42fd937e938f271c4fc808100f6287a4e3c9c714f54ce627984ae90d7176430e432d90ae3ee4435832c9bc3197c6f051558322177435c4ec18fea091c03885bc9c6f4ce41074e17a2aa11d26edc5490ad10dbe4f080618fba01821abc019002202a21a9c35306ae0dbc1b583511bb50d4e76083531c6e0d6c708435386a60db470b4ec19b86371c1aa8dca86df0d5c6eb83591bd90d5e1b7836906ae3b02a9fc01900220292195c709065554f632b836f007a083aa8ec0352a3a0212a9dc0b7107e03dc40e885aaa73194c1075517870a545aa9bc24d041d001e1198007050554d63e99228aa671f449cd525f88a6497aa98d087262554be0af909aaa5b14442a69168aa5718e41a15529822a4f822f3c5650bcd476e0d891db035951860d694610d991ece2a787b2aa4f05440b35525804a005c06f552386ea3daa28bc5170a91548600d8021023544ae2a7912aaa3f06ec3c694c9aa161444a64551da6c60832a8dc0c5053954660dd9188aa2f3fb443393330c4e0caaa8ad30503b541a60c687e50e9241a2a89c5df260b06d40d88063008a4c12a88c0470cc2089aa87c0c5052954362bb857102fd50f62e981732879542e0dd8189085a0742a4ac3772929540602d802f024a0212981c011023503c623181c30f2a03c23b5c7170ed54ade95b9303032e07822c7c5d30b1d015e2e780569d731af414d4e299c52385c760835d1d7138a67148e3706963b5a714c34906a238a2729c3ad045a0c8472954f7889e1242a76c7e7259953ae11682daa9cb15042a284cf022d538e2ef877ca75b1ce49d68732a74b011c9d251f18d0e47c27b7c47914ba3dbaa6ec6bd052d533e0aa8178a99b109c91154c5831a4554a5e53db8d3e1cee051942c8bdb1d041dd873a8bcf04149ed85f30bee150c2dc81d8823f047c3d7892b125e169c41785e703a1047e2f685e5023e0742a5ec18d03bd52a63ca87c2a9130cf419f801b23d318e41244dc59bbe378c1b58dc4a18b07a455d41bfa18a06fc8f44c858bae1f8c30c48c78e3e231c2cc8c848d7f1afc14c5481873e51061d18757288146ae8d5837ca88306d40338269048950c63f38490a80f05d4a6c53ff83360e8a9f8c1910e9a504a9f5d0652a014f5e00e8023022d2d1e2a794308ff71fec5a347518fbe26e20aec1c502b90cee3a8833aa4871704921530d8bba4ffa8b3c1bf27ad408e35f916681cb0e5417883eb01ca408c14e52bd804e4af28c5c4d323154a660ff930ca2d71d148b5419383264a628f2c60b23c940162e090049f8f3f1c3c053e986e64f7e3868738975b03ac0748baca7b3109407482daa72b09ac18d52ed88b24e5c1d3823d01514b0e23091d8971719ac39c474b8e961e024fcc9f900fa2e2a957c05104514a4e3318738a4fb1d2c3bf52678f3e0d843d152298f0e1e8a909c5770aea0d02908c7870f612e1e1dc88fc96d32da40798b86a3e7028c8f951fd8cfe1d628a0c49f22810ac602682b0a3e71774a5451bd887a45628dbc5732425146e1e6851aa35748441bc517d8d1e1bf28b0c1912711057619c815ca2a30804a20508587864212475c0e9087a1b6416c4113821a044a450c8a111d544ce3aa84510f91))))) (q (q (q (ReplayFast.packedGroup 6 0x2b24224845308ae105456b8acb0fa246ec49490150622513c55950dfa1ce437ab07c7cf24794a3694682269907583c6ef81a71905583e0d181a1197948ee91d82990c7e0d02b06c873125646eab05c5d9036957160c695c4ac072adcb0196099f9610cc55c5607885e10e4b02cab9225e2acab01cab72b762acaaf1c6d72acd4c462178745208a43e28e1c92d117a470a959c4bb0aa61b5c9599310a4671194a8a5045a466061c1909044aacb05d42c8555daaba0ce4ab255e188d656b608194bca34b1cb4a6c5137831a028c7be49fd85de0c620c0cabd030244dc8d28abb13fa079c54390c71f9656cc5628ab72a6b2acc41394cba05e280636c89ff925a23ec9cd49fda34a209c4fe895d12b6273c931809f001a2b0c3f19139158a2adc3c3901d125a23ec9ee94cb157d27f68d28a87218e31ac9018fcb2b6610540738ab321d22aec4138a0113fa1d1436c94cd0f6624b44ff88630ac20b6c435822d0fd64f6c54e54cba2de4b2ca6b54c98a9e1e1ca9a86d72ace245a8d2d11b2992273a8c1c7870e7e153c28891830dae532c8d254c9904e532455f956928462b12a64c561098e4fb443585f30a86475498c848f254144de55e81812b5a1b24413913729922ae4562855d2ad22afc2b084c727da1b3443585f315821fa42a191d515864c6438b94571d4e0f7c78e55df915a148aa64c9cf22374bfc88d5259a4b2498288dc5d90ace027c88d51378fce41fca76913724c621ac2fa856128d6273c55c8a8715822afc55b878d0c1a03ac0dd856b299156b655e8181157656b436489cf01c22ae42038d4f02620c740518cd4ab5b027c2b392632bbe1b2455d882715722b0c20392610f1a1f8c89c8917158a56b455b9031203a2a1aaefc827001a43a454354cba99624a29e0c7e9278106060c08abca47f045489641818302289a869c5c30e2e434a0c0c181157648fc59795e0a47f060491f40e38096038c0bd523f95764d8455d86c9247e18440f489cf0bce56b455f87e30a9e2b0c1e78ef0ab5b2b1455d85e7157e153c36b8f530dde44bc55c84071e3948fe93195e08303060455e51758a221cfc3c3860b22f24694494892d0b3a228c45e81b92b5a49e20c0c18120fe2b145138827247e2b0cad485670ac245d291fd07f158a1e1c41385cb0e7e577c2fb860720862b0455b8717077a48faaefc82727da2cbc8bacabf2ad2273a0c0ca87144e209caf18ac32c02273c9318b2f25fe1f9c5608ac50e2e23cc3c3917528ae577c55b843503022ae2b00c1e3144d578e3f492632bc557fe2b495a8abf71b5c7b048278fb6209a5cdc1990e9a45fa413cb9b0fa2209a5cdd5fb0fa22e6aafec7cd0c3957a6af49171035957ee3d488270fb62b0aafcc1bb031246229e5c56510d549b6a768abaa42b07a451351f18cd248527fecffd23e1209e41387df1575209e9368ac50f9a560c2a590d70bea33ac9e3907f19d251ac8df868b08aa1b3c55993c1139e2a1c55c8ab701d2542c4138700a7834f1c86b85f519761d249e09263279549b6afc87130bae1f34ac186190bea2b143a48ceb20fe33a4a358781082a11545598a270d161f349668a87157249b456081bb23122afc2b08565157a273c03e956aabf3477456255f789e61a92200c2e12a1d06de0db8400aa471c34a9155f5831e06d25c3c187170d4e0e1498400a5e34bc41a2837f00264e0a9d7d3af06f557ce31c875706860e8a965c09f213e550c0d6818b259516062e08580abe33714651559d8e925672af7c5f5190957b62338ce8abd74d2ca4185fb237d57a602984b0abbf577c55a487590ea20bca8555e784864d24120863b001e14320e4c025005207248db55e583c6277aaf1c1e3139d412e20b904aabc307a44e755df82ca2b02aeec2c500be3ec4aedc0f5103a213aa72d4e5023957660a480e0abaf200404155d585d24cd2ae9c3db068957462e9858aab9f224434b551782a2545aae6c05d0ce2095c11a432b870a0caa83cc26b20f1214e05d88528e4315e439053bb808e4eeaae5c63f0e7149ee34b927b010d572606989e0814f134c05355c781a626faae2c09d1ef956060878f90a3ef0634a849581036a06c42b4808b02d647daae1cfbd0b214e5e0c89396ab830b9c493521b8baa158490d91d4ab7f1f8400655afab5e490aaded1ad0c06464aaddc10327c156e63aa83a6ab6f034c29255b58976155429851638dba458a460c78f0f61219643288c0a47b1c5c39f923c99c7176467155b388be31aaad8c7ef103203d2ad7c8c3116e470a8c6c7e30e92463282ec6070b9a1cb49da959920b914f683e84630f2a16ec29e81dcab5b039c0ee517787e645da02bc17700ad56ae22f90b8ab53175c3f4861cab4f1d243f19190a26b1fa489a55a58bbe06faad1c1ad224213fc66e4bfd8ef6538c3458bfcab43025c0d95265831a49920e2c3f707fa0714987559f8cba491c35245ef8f1a15ac38b85ef12424132acec4550bbe1b92acdc7230e52415aaccc65f0ef1565e29c86ee964b2c94218843316612c96592843d17055256335949507ee4a841b9870d1fd64eb2a8ac18d2a2956563359494ab270dc482c55918b7a13bc0da4ce98e9233a2ac7c20103fa0e7aac6caa515622a7c21e8439150a3f2c551558b83861e5423183fc8c4f189c11a558982624caaac3c13101a9001e33986ad058e) (ReplayFast.packedGroup 6 0x25542df85bb0eb6391489792bf20c24ee43eb889713551f5e897801f0c7609243ad94a506261f5c4ac896912c208b473d494b824226a44a5894d0fba11e43ad87eb092e005c32280290c664b340bd89850e623bb24a6c9550b7e16ec0e186410c76118c8ec81dd05de1bb22dfc95520fa16fa4a5c3cf076e252a2dfc955135204843ad94a70b7e17344d1906f1eee25344cf89af13661054b0a49a382421d6c4aa94a70b9a16fc4d48f77082a1f7479e89a3129626941e7923c9e7b10544c683b70fba005c0148025003e48f4a0449a992aa04843ad818d03923cf42ec89a89e7b255486381c9839225b245dc8bb12564aca756c741030e23326cac58b06ee16321bac4971b2a16341ba82e107ed365617092a09a87125c00b802902f252b42c849a99f96529a4d3c90f20c125068c8890f8b7641f2090c94112aa0464090897488db17d489a4121931204849d593fa8243243c0e4896d0242262423686f388c24632236c98d02424e4c49490150f0e1f4c0f3893b0ff20c144ae412192c2007c31d8249004a2504090842108f22604322802901e61bcc1a2846d1b2a36141c28d988de7260407984791312190431d86f30e921f8c37694a88de7007c31d8025128204844c086410de611d46d6898c93331034b0e499181a6358a4a0c941133207244b689912aad25064cc89891302190431d863312ea41fc3f486e90d86269cafd8940934f25d483f898d130226763e89568933326244ce81c9133226a44d995a7134d26a631986410d8607244c084970c7641fc3f489a90dd2498c9d1912f27723d224ccc1c91302190431d87a90dd218cc32086c3133244bc4d386d71d5926662a786330c821b0c36b89991a863ab44d3499993323ab63f493cc9a8718cc32085d70d86350c75685671ea53ab64b484391d5a1e1c8b54ead9356112479e499d9302267436b87d30f0e153cab38e0b91ea4f724cec1c9133a25b47058988933b26240e489810c8218ec319801f135255941c086e9225e09242a787df0d8626749dc841f1ec23d4ca1a8e7f1e7a184416291b707e23ab2705d12f1c15138e34984e29c171d2495f90609bef070c93f4dad8dba10e46d64991804a007c90195b3023517be08c8990839307244c487db0bde260400b8029004a007c6fb940929da4ab44c64df79c1625242bc8645039218cc39887170f1a005c0148e0b02f6170c2f789811bee41343f3898d0dae068c94e504d8c8218cc3618f629bef1c5c4798df70fce2632705c5ef0ad6260438b8e0b20fe531c4aa4e0b931a23cc0af811923de06344aa4993831a49a23ebc68f0d22264a2f7d62d12ea2604b1787e10b86182400b8029004a007c28887d70e2e41342f7898d123a06e470588d7297646b497a562fac5a25d40e48985080e190431993030d8625241e78ed2ac5b07244c4562b833253e2406c187101958a62b592598f1a18242889258a7474b349d15557aaae25229fdc1e512911f5e9e88929202a1f5c24b80170052009400f840727f631eca619408ac4f1f6c4d856258e2e26bab11d39924964ed2882d0152209585e17d811a9c1f38a4b0b8e0f06b1585e714836106b1382e0dd89548393382c4aa81c912ea1fa483f898d1302190431d86330dd21b0cafdc7d12bf5382e0e4811912e926f636b88fe8393382c0e48948921f005c0148025003e4bd20e4d61712aa260428881c90ad6243c48b87508393101c1ed86410c8a1f7cb1187e30f3626f430381c8937b53244de5623802e00a4012801f2812181c86b5621915a1482b0ec71f2035585e70589492c2e2602b0dc3b30919585e6df87df2756585c4d284072991585eb0b954921f1585e6df898cac230ecc44a4dbf831a36faaabc1e91275382e7059556abbf1e3c36b87b0aaaf0794aab5565934a06648885557802e00a4012801f12aa26342eb8d4325ea5446aa493929c17382c0f289549c171f8c6428ce90bea11ac7055433892e005c0149399276a1cb40bc51118e9a4442a10c5c5081a52fa1c9c9350e2e0e4a9f9c72d23e54fa62e9858ca36f070c8db53038c0e4f128f9c5d32ac944462eb942084e709cca884d438e9a0664a104bdb8bf616f25d4cbdb0db62ea25d8cd430ec635a25d1c2e71fe1296e1b2941892bf3e342ee91108ef3175c3f1877891ff12ec24f89088a4714442a78523286614ba291c127273623fc29148978fb64fca38ac66b27d115f615593ba8a2701441124163ac324c0c3c681630a26113c22984570fb61c545d18bb10e82170c38b909b0f3e057c490891d1196235c2be90f30eca3dcc24e8b6b0d1647cc52d47158a261f6c229841515a61c5ca2b416382c6114c567451388ae114c56b81632c22114c3e889d1159e2b543f495830ac255a456844bf8c12144446795de82c7114c22b816315ad12f63ed889682c71f44227845315924c0c87c892b11ae24a480a8f8b115e1d143c7860b2c3617042b584532c3a061caab85a7092a12fc25e96170fd2560c2a5849f24861e7c290816302c2257c38a871d0a25587e0af9242ac3b4c0c87c84531452586c4948f8b031a490c0af91eeac3758642298ad2ac33123c966561788a62b52981c44908a62b2a94dc0bb25364a3a469c17f001e4c0a296c4bb093e144446990d50a5958563e783bd247918ae3e7862aa15b05d4856561382ea3f72b08c44f08a6)) (q (ReplayFast.packedGroup 6 0x265c59d86d111aa11a4ac58ba1068a0c945d246d38d9e16cc2fd87cb0aea15dc36986db135a2d5c46a84692b162f1c1a28bd1064b0c9460d4a5796661b3c23d8c1f0c4e30542fc85b10b6a16a459e85490a82050c18d848504d22f8c0da81a70db2295a59ecb330db21b5c23d8c1f090a2e9a59cc7cd166b17c42d4861896672ccc61085a90be2123c30c4b338d9e11ec2fe85fb0b6a10541fe81db166610cc59a86d716792cd623d8c1f0c4e30542fc85b10a9215047f78143184e570412d80bb16422fcc18682a715652cce36c8b3888f7189c60a85fd0bf617e42d885b30b6a0ba4a0e82e705ca15246008c2103c20ff423d81cf16a252cc5aa447b8c4e305417282e7184230040e78627182a15d42fe85fb05ca0ff42bb8c1f18420f7460d8345047a11ec18185b505ce07842d885f905d2152459a840b16652cd623d830b060e0c0c2da8627182a0b9c2fe82e503c230041748c2b0b6617eca0e8c1f0a523094a598b31166a096c12c82a7184e2f8c5f984ff281952ce3138c1505d21b5c615447b983e189c60a82e5184211ec2fe85fb0b6a0b9c0f08c010b6217e41748549185616cca0e81cf16ae1b5c5ac52138292185a5c6c1a7264d222626b8b8c90ef04ac04146278c4e1f5e1ae8c1e8c4f09342b892131086202431386590cae194c6118c29185a309c9c6930917e62f8c01c805d0262021404184d3034a42a46014627a426210c404884110fa093410185750aee16d42d494b3184601044448bf30fae0e041c28c1b04020d0460f862710ee2f8c02e81b5090a069c04383d909ae1d6c61385710aee12947ce4627849a484ca598c230082300471b8c2b0c4e1f5c1c085b50be216a430c8e1785da123c3de8e168faf307c4448bf32426210443e824d0ae215dc24287d707a6300c0cf84a49113484ca598c23108221f4126820329aa307ca7a8c1b11120e042b884850fae0f4c601819f008a4e8a444c203049a484ca598c2329aa210460f82a729ea306c44485750aee0d141ed848508251f5e24287d6a9eb0e1411585b30b6a0c7c1d285fb0bfa0ffca7a8c03008a15c42bb8aa315e205ec0519557893e2bb2a7ac57702be500456c54d5a42652cc611804110862024126956517c552ce42288911086202412685710aee53d45f980392aae56245f1805d026252cc04194d5180556262ba85712612309c33884b109a61a5c3ad876118520e4461644b18ae212c2ab2c05d2b11555e024805317c6300c02e8131296554de26984b0a9eb15c4a7a52138ae2484ca9b80410072308c5f994f5a71a30a2909c24d0ae2555a313c24d045615c42d985b5074e484c3138849107a53d4aabc659184630a49c68bf3264654ee14f86c8a9eb189c426887d109220f42d985b504560e9c9098c21070e09342b885772a6e00b401e8c0309020f4ca6ac19f02f5189e2d985b504560e9c9098c21070e09342b8862710ce20eca6a913f046a309c30f9537008200cc611930917c55356126857100020174a9b953917c6196461393091845484e1a3834b2426306a313cc1f18420e1c2d985b504560e9c12685fd0bf615d42bb835d07fa0d1460d83dd064e0ca40048626a99b1ef43f54877808615cc2bb80bb10ed531e60381a517cd52ce127803306c606949b39536a95b545c40054578a52510e998884f103a03daa1ccfd92b2a162aa13c5c521354fee1e58b74a79b18b431786eaa033007c01281169c53177405190189b9717cc2a0453b8b6214ec3024c93818a045a471c8e31b96324c6e383651bd90d6638f8b1a86ab0d541ac8e28a77b06441d24e0f8036008408b435586aa383a3f8c6eb10b21fc29dcc65d0e6d372e4718c9306ba0d846e546218c420a121f8c6ad058e0fc27f0c74d0e9211d21f8d3291fc20a0a1f7c3f107dd39161348e44a747055c0bd51ff838647fa9bcc4af23be56629b8c0bb027a14e40369616a67b0b34a9d459b8fba166a3b5c5c30ed545062ac91409d8b1f547625327805e4cf2992c1912b714c5623c95be8cf31d5433c52e58fb2533252dc25914b51de63a4877899d31f8c67452bf827a4b1a8bcc7cf22f14ab69de8118a107420c08c529d856e4dc235fc2bd25c9168e06586be8173168c05c51418b864502772c45d1dc949fe30494b2a4d3153ca1a4ec58a9e3b1285ec5c3217942163ee9084a3b303b4a6a51b78fb653d28c6c1c7288545d63e79456a2d71f74a1c51238fb6509a5b8c5d72629146e3f0851a948b29145b84bc388522f0a843c7ad210e56d2826c23f074d3cf602191a286771e5c19d4eed808602fc9bc4e7b834a021a722c0672ba9350e237816308ed0bee17d93249367388c12b8dfa93533adc1c48ee0934b1f9435149a38c0a16d40ed499f8c5e572a4c0c1ff00220094062850c92d3543c14a81c103b925462ee8099813206ba4a5c2f9264d24ce0cc91d08faf068c1e945ff954208b456c45bf8c62448a2a8c7df084e461a1bac6e70bfd07262ef91b482430cbca6993a10531046608c8975039201840904119823207260e489551f9626040908955135216fc2d781c30eb6009400f87d7129641fc224927f02360dd43ed896912a215444994969802e00a4012801f25ea172c00b8029004a007c1de898d28121b5c4a6c717253d154636b855122e90dd624b93b506ea350a4a5c94b12e91f5e4a589810242) (q (ReplayFast.packedGroup 6 0x10545b4928502f200b400782e7049100b61d58eb303f2057c2c4802d09263b325b4ceb3071239525aacb330f2a2a3c59c83ab0f2a1e4419f8415081a180c2fa81db031a05f464287352ae23aca59ec4150c0616bc0ed879516662a3a59cc79515d12cce3ca911486471e543c885df03223294a4581b0805b0eac7658d971d66377c20f832302f200b402580451a7632f4059812500b656c2593c25d1bf929fe3e6800c8b03101c56d41558b0229fc0aa87130f0e209c55b8423132a46ea2c0ca7f02aa06043898827032240f40af8b3318f6248448f88cb11f616045938ac094ff2ce453f8b3d03012c9e53f81810d9a152c1848b2715392cf6413855916561a4c1848a9c94ff177c53f87490fc60604642861d09a617d43e186e70ad129fe5628b3d156e06449f89111246629fa5a8c1e7139d2cf60aa87132036101c4e78ab903ce56cc5434b27904e1a4c3834155964e055454e8181104e15643498707165623d459c9031084646ea59ccab90de62b12599c40d080e2ad455c845920412cae9df8750964f2c9c0af8ab70bbe1d343bf868b030244e403b92fb276a2d0c5604b27a07a2ada0aac155061229fe4e782fd83ce2a1a0aad1dd031a2e6c7be9049008a022c0c690492b6605540ec81db05fa045453f834720b22adc20683ab16422e5476a86d7172d2c861d5840715030c847594a7f831a05540ec895b022a0464087816b156905560aa81c112ba256c01548a19142315a52bc2f32a1d29465b5843b1641290e32f93389437286c62c45758aea302a50dcc5b0ec230f24d6cab7158a10ec5434997a6c22aea2bacc5b0af631522b9c1ff0aea15cc35a86670c950f561ea88e990fa2132450c51f18a9222632b8210896f09949a1432d896e0cb41424879986a531c51b47d789a61a92202c5711fa906ce2da85a9036902c60588c0f0fae21e45f180b1181e17f42fd85b50b522224925866b1806228411292e3001e307c1b98c1b07fe30740d981a5144e2894517825304be10141ee8c15184e28c46109385089a4d52450c87917c602c460788892496300c018824b04c609c460a8c1d184e017433888a11846135c73d88011fda08d41c083851fca306a450c05d0162303c9258c03006215c47eb911d09a60d1c1b98e7b295a306a444c8790162303c2b885b30b5230b445088890496098c1388c15183a309c3bf864f0ec23f54613867117c601740588c0f0b6216a46118509006a135c34b88e911de3fb44048235010e0ebc1c28bbf06e2306a444c0b1181e01446168be30b6216cc2d48fbd044a308c60e8661184e1dfc284876104be2222450cc1d10f22f8c60180310162303c2b885b50b5206940d989970496098c1388c15184e0174338864f0ec222846118fd709a649ea4cbc87917c606940588c0f0bf617e42b885b10b663ef4611857b14a2094c12f8c15184e4e147f782e9283a30ac2a48a810dae29fa43cc0b1181e21e49dd8667185121e60588c0f0faf0ae461446d380924e2a058c0b11839189e32f850488f717c42d4921281631f5c3138c1503fa15d42b980b118561a0c7228be30066096423d847918521abc325864d0cb6198c1078c27185a21043b0887d034e0f6223dcc1f090a189c60a80b1185639145f1868303fa15d42b985b10b6616a461486af0c96196c3318665184e30b43bf8c230a121d8426b8bd8864b1abc37640b188f6189c60a86d301620c947f78c2710ee1bdc612487782860c6a192c0b10da60c94367847b183e189c60a85f90b6230042a48879184e19f49a18be304b221da43cc5b10bf21b3c2a48c0101621b4c192847b183e096c43bc48516d102c63698325039611ec3eb8627182a092c134826b17c6309c019953910861bdc40a8809184a30a40588c0100b6069c43b40b182860c64ae0829f057602c4ac38bf28da71b4c19281cb0d9e11ec3eb8627182a17f42fd85b30b6a16a42478c210f960ff40e78c011fde309c12d887904d20c4c5f181b52b82069c05d8bf3026226fa43cc1cb0b6616d49a48b2507020e8c5b5843510f11b4e59c8c2e864b1b3c3138c150bf216c419285491fde309c4cb8627182a16c42fc86cf064a15247f78c2704b615040a18a5708f6307c2fd85b30b6a16a4369826917c630a44d687cb091e0c640da82bb090a069c5f98131138926b63138c1508f616c42fc85490a823fbc613825b0da609a45f18143183e26b418c82bb17e604c42428a1a935b2f8c2fe85fb0bf216d42f885a9091e06d44d181a714851b4e0a185fd0bf616cc9a4831b091e410c3e58b30864b295c23d86d3164e2f8c12c89ad164e2f8c12c8a570da62ccc367847b0c4e30542fd85b30f96123c1928c2726da464c59086db16550c965938be304b200cc52b847b183e1f5c0f986532a7220ec2428324964f295c3698b330d9e11ec60f8627182a17ec2d99343268219f4613825b135a1f2c8c9848f090a2c9a599c6cf08f6189c60a85fb0b6616a461787c316664d0c33e8c270f02096c3b18b9296671b3c2fd85b30f8611ec5f18259135b2e4436d8b6a8da7189c60a826b184e1b4c4cbc6f5185d1b4e3138c1504d6309c12587d704d22f8c01995391076194c52b86cf08f6307c0f985fd0bf617e42d985b50be216a40da8485034e0c9424787cb1346290a192c66f0d9e17ec2ba85770b662ea43e586d3174e) (ReplayFast.packedGroup 6 0x65422b8b770892113c0b1831113e21f4436c8b6f0f1e10545b6874513fe1ed24d2c639201106560ca84910f9a0c0c188830d0fd2508c55789cd07b62a7cac68ab10f0e28049e144b78f0e26547d1436587ee49c41fe4321848609143aa93fe832b12441818311061a2a841b28321138206542ec89a523a60e7c9d2862d096d26963f489a4832b2c940d69121008e4e94946862d0c624d0c0ca4b2580a2522c19ec631044d0c86186830315424a14499833d06060c3454f830d154a2a8c215832124b50d96186830309220d945b38b2512661f9c5c08b6b16c92d9e5b38b8312662c963f38b2497071f9c5c04365861a34ec7658e2d17060d941b18f0f0ee6379a6cbc4091d9534ee2048aa497073b2c716834b1d7926964d28aae92674a140cc81df126657cc7f84b25964a4cb25b5c42f16d52e065c1843308562e025c1cb7908722e0a51ed13b0bee435a4e0c9c11a7628f24e0cd971a7627026cbc1e3144927ce4f98a4703c62c8a528d33b14a22d9269dca8503c6273263dc32f047a0e7a388c3370e21315e07691629883185c30d85d70fd530be0c69513227526965508aa5154621c454246278d4e177404f909f18a216e43e58677134a18bc31385630dd90fe62a085430d9e039c1fc87b491a7548446944db8ea2136c48e4c2d8bb246d2615c78727263e9c3fc4c29a5b206b20d7c18d035d309e53d90cf0df930963c387d3079e1cfc38b910f1269308e347855f0e0930860be93a306f5307e2dd85ad029606d260ecaa3079a2bca536cc031f560f2c1d98a6c98374ed482394d88f4f1f7c3d34c1588c647fa17cc2f900c614e40a08c0f818a046a601cc0314963eac5294c0398062dec1de8b8898070ed47d58b7e9803194c12e8f6897e728a436d8a3497c71ab4163828297b316f42f881430c2d2f4601794b6978f04ec9474bb38ba216f25d4c66104e21a920ebc06b03ad2e9e33082710d452e96397905a972f4ed4254856896671e443c990572521189e31386a6964f468c007928e9503003c8c745898b12328a53fd2cd02f91ee62b686c286b31a1c1d44323a01e17b2016c02d06b217d43f390d70646321451c43238fb600b43f385f521ae0d645158795145e41fc5118871145a44cc22887190eb653b439a8f410862073c51482ef1b8100b61ac802d0f2a180c57b8add14620c8c5848a810f722c9c575887114fd2c9e0168a81164e1ee41ac8ca514612c9e54087b90f6e1f340168add06462c2438c879515ee10241ac8a310f2217d419f948b16662c9c39a8b072162247446b81910f9a1764a7e8aa7222655bc13283a686470c8c540c02d06b255445184323805a0d645188add0f2a2bdc30187b915021e543c88323067d2a066528aeb24ba29fe89d8a9086b357bc01687910f2a0d6456d8add15ca1f9c83f8a8b15021d542288a7f07a206545508239158e10c4966873515c61c5c93a4a7f805a0d6456e87e729da29fc5724a8186b200b456e87e715ca2b641de94ed14ff2b8c38b87350fb63c0a1acca7f20fe067c3ca8a8102fa1cd41ac8aff172e2bf21acca810e6a067c0be8a7f06b22e945cb8a96974b17d44388ba5172e57925d2c3c90e321f9c597926f1bc605945788b0f162a44cc3c2c6cf112d0d662048a810f0a2c6c1ac923723312a06a768a7f805a1e443ca85f516122bdc1e48409174a1734164948b1502553454881e30c3229fc4ec4a8195022baa5d2c19f02fa2c9c5d0c165160d2e5e1e481650e36378a5cac7e721ad2e4632f865d0b152c9e39a8bbb1bd9297600980a887c7079c4e9402d87c600b430185f5190a435c57287b900c244ec54543e397221e540168581172a1f7452e8b2707c6105c56d43e38f2a00b45c88581172a1f7452e875b164e53ec3c8833f0f26180c1f18bb2972b00b42fa8c8515c92e4630191ad2bde00b4572806115152da625d869324ad2d7e2b28ffc967b1d242eb91dd0cba1e02590c34d1bdd00b6016840d16be2c82593cb3d1d952c863ca95ef164e1e4430191ad067e2bfc5908af296bf1e143ee83c3112a45aa59ec7b91db12c9eaf78795164e2ce659e8a8e964f57bc59387b90f0a17d486b92cd167201845aac1e514712ce654c8a23152e1f74a104b27abde00b420687910bea31045938a990e323c3c39a87330b9a15b47854b2780c206ec0f281e71472278486b85d90f9a185c2b29259162d16265938e66805b17d46428b390c0600b48d685890f2a2d545af8a8f15321f740f486cd1396152c2b38a930d1e2caa5afc41b16792ce6301802d235a16243ca85f502fa2ce45af8c850e692d7e206871f1bda05945aaca2f0836288a164c5cd05912d4e55c841915652ce657e841b152d162601684150f2a16241918b39167b018457f4b39805a162430191ad0f2a2a3a2c4c603005a46b420687950f2217d420d8589291640f4599873516be120476b4b338ba60b222c4c02d082a3292016c415081a1e543c887930c060cfc599802d209657bc1f1913b15190f8e20a8f6f1d660f8c7478a8d03ba0b84a8d402d8bea32145aa8b3d16720eac59987950f220cfc20685fb0bea0b24016858b092e162495e92a316d20d540a9866d0d0e41922c4c5f50b16125c1d58415081a1e545b48ed703fa1c64a8a8b52805b17d43c88b55167a0b2459c8b330f2a0cfc206860323c22a3c20a913b0756)))) (q (q (ReplayFast.packedGroup 6 0x10c4569914328fa2ab249ecafd16361f6c49e8bcd21a324a480a944f21a924f686881bb07d22c6c3ed911b0fce12441888455062624f2868d0d1081643561888ac0a1a31e3458d87db0f46245c48f903111f6484c5e648c9813e23227d3c69112052eaead487e919d615941858bab0dde3d8418886c89d8b1e5422587c518a2052c4354e539f264e0c3254b99a75630ba5b4c55916d12c86048950694d71e8c7d3920a927b1a9c3648b9928f63d6a1f4c3e920fe2c743e88a6b1bee3f2c0738af10e8a24f456986d9205e10e449687b311f62c542f38b20927b0fa483f8b1d14d63f2c578874503861e1c3e8912f24be277c1818b151582034c49e4a6b87d241fc58e87d115fa29ac56986d9241624a4496901511f6513c560831116434e6c4ef4a6b95fa0fa483f8b1d0fa229ac4ef8b21133a2c5492f85f727d92c861f4907f163a1f4451b8b0f16421fa458d919b1d8a4a1c9f04b2193be0fa483f8b1d0fa24344ab48b1494d70fa483f8b1d0bce4c5cadd8b150bee2bc49ae8b2f1f522c3a1f4ca9707d22c822c9c9df1582034c90343e987d22bf454b8a3706160c441898ad30d922ab42c984d324c629ac3e687e9163a2c6c5f0c787087a172c1e894868b272ab451b8b0f0ab21a4c2c98b150aca56a43538f4e8b271564a5a90d50b250fa654b81bb146e0614729830b06222b4c560843107d246243e687db162a2c6c2b2958297572f8436b86d917552f7e2b0861c94d733ac3f3926314d61f6c5ef4a6b99d621541898a6b1635434622981152499228e45188b912524342906c749241948de3a493072739484e3f3913324c61b3c189947b0dfd481e36480e11ae147fe36c939a909700b442551e18ef61d1c39c51b5a442433c8bc4b83aabe11145c148bba69a22ea729ce5313bd2406227958f12012c8659089de94d729ac353947b1df5466e58d8af1161e1a3c3fe51478abe5212729ca3703c62a5a5e6cb1d228e2c6a590c1e3146d0d9e76c8def16420d9c7e08f308393264c5698af1130626141ed8fdd03925694ae28ae320b22ab49a08e52975f4a1408781de97332f345cc8baf08560fa2810c45920414666330866b0efd463e2a48118a2c71114810c1912042557288ac22d0776398a858c11502312e4e21a81bb0f1e10244404b8f8322506a480c5d923a6240402293c88a7702748da44aba5fe173430383130956365429d44aba5fe404418986a729da1b342b2854b259a1f340a5814906221b24858910f222a1fdc5c984ab171d4456353946304be096c64c510f9ace390c1538f24a1631b342a592cd0f9a42c2877c251194142c656284ab157d36567ec8d9492673f2c499504b8f0e1d140c4843b203a24a4495901510e61e7c3d192672501412696686cd0a961f342555047887a03cc8b144ab8dae1e1c2889567115a245c2555045886a577a2c9c5c90102138a29dd2c1287219d42c941af8db6225a063c5d9035d01be03785b10c0a14ec06350098b022b72803c2511ca92e865d08a309f573e3452283c1077e294a7c6ca4514ca4fec5de4ddd8bee0ffa590cddd06922c826eecec306be37727c3c15903393dbe2f985f701993d0624c849b0a820462787c335200d3b8e00a802702f645420d5c609297106a60d5950d03513b36087850c9d7b563ca57811901f53a1e02893449ba715646e7c49f0a4931fe63f81a1034632ba63fcc7f034e37421adc0c903b10d3e1a78dd11d360d6c743434f869e374c1a68e8a869f0d9c1a78dce9d671abc7c34e8f80224b5273dc66b240938b602382209be3177c83a4b818cfa4d0c5c04ddf88a24c926e0c5c100fe1a4c8774d3b8362062ca004ce189e642a25c1d207032242d419794409703064489c8f8d0d4d2dde404932696df42d4a77832f0d060c825b6c75503320e9cade82fb03bd2d960ba81ac965b018c08e811b038244eca9f4b238d0e4d0a4acd3cd1fee1e9637793cd235d06563d2819506060c44186895920fe2a7c4e68ab115461f44a654959889e428cac789fb153e113c8519135155e53dc3e6819903be3f2c83f8aa516461b34acb8b2d144a113cac78ab112b21b642198df11dc605dc0d3890119c12cb60af94d90e2628942e581a315621b6494f4b23964628942e581a315622ab4219923c96472ac44798aac93f754542ec801f002e04648da8b650c2d1e960ca830306220c343d289f113824f24881815f164612443f489fa964727049e4815f088a554c4fdcaaf10522c8c4ef88f313f52c8e5928b6e905320a459849f188a250c2414c8f316591e96181830d10521e9454f8b2513e22c8ca658b3093e32db455848298f4a0c0c18694230fce53b455689f1153e2a140748aa515462aa4a8584bd093e17044148aaf1f16466c8ee49f1892210542ea861d0ac22a7c5428aa5154657e455547a5861a0c444e64195832a1e9422589f106060c4418689cd164a2a145b7cab1153e2db65008fa28f4b0c4418689cd061a065424789f106062a8454292cd155a2a9454f84090f1a1c7c07487a5122e3ebc818950b1f462a8c2288ab096d74b340bf4b67821622fa4f8c195091e0c0c188830d259a27c443590d7031a17642fb91ef03b206d4469804500c62d962b080a893e30654224830d154a0c340ca844f08ae27c40b18415144a2a8c55887450db21e3c82287b4964b1f4455849f1861a) (ReplayFast.packedGroup 6 0x2f4c38b8bd49147182c4515313a73217343039460a60f05e4a6794768f471e1c3d1504d9c5a088402881ac9bdf548c6f747578eae413297fce3306963afa967c157259d49d693a92a4a5fb06442ec8303088a520297dc43d1f4d306e30385d718362e443bf4b85a4ae14121f4c6d707d124962e58691124927d65c289f50102285a5c2c07d00f62e1297bc92b10e623f2958c43323854a362af928ca4bf114c92f811525612e66227958f17314bc63488194a5b354c45a352d58e82061c20f838e8edb1d041db876ca1171cfc911908b21e54b2e20c8894942724d44ef4a05940a284a5bbcb77108513ae27586a0a5830bec1d352bd893e29a2959c15f018d4a8e232958f21614a7e2a9928d8d1e4a32858d4bd216254528d4c15f23514a5e2a993e681ff4a1407f4b29876e2ca4a5d515d8a1e4572571cae321ad4a46972842721fd4a3636b870511ea22dc81892b2975f064429b8469175d49762a7925ca50f013c06e48818f1e2202940cf41252d203639592fc89a33f2c2684537901a14da7d5c4791f552e3e3a68b8e8b0310342c0527b88d22db2536c47914d948f61a6923ca4f3170cb07520d8fca4832600c03318011c463cb87109e7b04e479e527586e6511a583c1bf160d49ce0279144a3ef0bbc0a190a48173168405c453b8a7647da938d2f1067d499e2ee959089d318b427446e58e921b9208fc60b023d49763ef943487271f741c9525b8fa6532292bc4972595220621788809d5b172c75652458fba53fa91ec2532a2d48d60fe95e6a46702dcaee488780ee56123d1c5c5297d166e20b859a86b324743d141b78386181c2e68571065e066422d958f036e1e5c44341b7836e1d5c1ac4a05882e107c5024fbf88ce3efa909d11d2c452eb65d68b3f01da2d7229ec1c30a79481e5c886a082bb05b40ae46278dba189a846c4990936463a599cb332119394e20b8eca86771164ac7833a98f71f8caf641b79f2606dc325433b86761164a128c7b047e405c197942508b207f472951118bbe1cb40ba93f3035a44849034ffd87ee49cc1fe44ed88ce5344ac78ca489a30634303943d0d9a584c2b885d70e9a44449f8903d227213dc0b6887f09da3ff4268952b074908f60c6911127e248ca0bbc74d033211944b7872d047a05dca6c4f7baa423dea762c6dd1d89481e97d877ea3ff05b40b9810ea38b108c7d451c38dba470c989456d8ae215b47f351bd8a8604624d4c9a91cb908f60cc823c911b1d34446423d8e9a08f284bc5af03b1153657186168a5b17042a6852c9edb40c48ab40ff81fe06347b685e70232425a304c6092389425e84b802b02e2031a8cdc17104360de28aec0e70a8921fe0c691f510fe45740155183884e1f6481783ab21fd30de61b948325ed08f623283a3074e0cc411e9580a2c7063c04481b4a2bb2eac5ee44e1a1f613828a9c74d272d15bea82856ea1c3084c9d090e106f1450e2de86878d0e552a527c6d7149d44568a98706a1ab070c22f92348bc704542f148939126586a820c465208140ae3be902b0f01434634984e4a0cf05c4ad048d591aa200282bc46b06ea4a1408c8ecc86eb11ac1ba81150b76077a4a5c5ad0b5e419a378c04306ae03721adc6f112960d6a762c0ed29d5261631c8984967b1f8c59e4ca58dce046482b4c2fa0ca46fa509ca130832280a5e6d1f902392eae2fe81d895c717dc0ec42d9883e0b624c2c63f0dd9260e3498704927b11ac51e487fa3ea0444015480d8bb211a485191ad2b7a52f459785fd0a7e4ea23dac7450f65189e07695b48bc70634ad5459388c64a2a1f4c54f24f10f9e3048741077a1a3c2a9907b0976241440688b70bc507262e5807d22b906fe0df83e7152e0fa49e98afd130a260c617844f0392277c8348b1d15e21d143c78163082a1b643da846d925a23eca9941bf963611b457887db07d20f9c54b93d315fa260c4c285d920fe2c749ae917521f21c644968ae311f606fca8a89df23fe058a236c3e907ce2a5c4c2890087cf0f9c2368ceb163a1f442c989df0aba189c5e68af08c4f458c1f4459387ce11b46758b1d0fa22eaa236c3e703962bf431389df10fe2bc42368b1d0fa21fa42c98491060611da236c55d07d2260c4c287e52b3a4f1c569868b01d2542c41688fb0e021b3c23691be90ff554c1f4462795fa0f9c3138af110fe2c743e890d1212121fe9e083e88c4f0fa4aa983e787ce2c6c3ed862713be157449e8af110fe2c745e6d091087624b447d8bcd248a2b4a5e6c4470606277c56086c901c2034c6ac487f927a2c6c313887e927b2c6c3ed83e70c4e277c2ae8855163a24f41818ad32ab246f249ec9df07d22b0436480e101a6353c2088b8315c5189e1f38b1b0fb60c2c569893d15e2189c58e9091125621cc2f683131559189e49e8af107d20c2c58d844b0f2a3b141898311155a189c364869107763be249ec3e916361dbc5c18b0f15c61cd418983110d1e1c6435386c91eb10f9e57e81bb16361f6c306893d13be15741f38af110fe2c745e69183125a24bc58a88fb105e542c073870727361a3c3678f85161d21fe1f485d915e21f6c5ca87e7286217c42c9830d08aa0654a41911515a50f9e58d87db07ce102c56089f1163a2f3449688fb060647fc56943e78aba1e340dd8b1b0fb60fa43d18917123e21fc81888fb179a1144652831f07ce)) (q (ReplayFast.packedGroup 6 0x1b9c23355e583ca28a2aeec1e9146942060e78d02983b30741d983b7155d02660c881710131252e235908112961862aeac7df23b14dfe9bf930aab971f4436c8f60ab8b1f446b855b98fa248b2acfc56710d548a63e89228a1ef56e451583ab145937c686b85f124c6175c87b8df10322430cacf51c58fb247124cccadf161e266457655bf84a232b2adcc3b507822b62adac1e3150d4ef63a693bcab6306ec57b4a838fb61f445414bc38ff62f0aad5cb9b13a951ee3ef87d11615504e3e88b60a51b1f54946532fa8264cbca3d55a785d60c62ad2c06500d213daad0c1e515310fe625c83f8ab3b1a3c5765547aa8e241a45dc68f0aa622eaaccc1e7152d564625e8180a36746cc47a50b78b8e42da989c15f19c52e962ec860702ea2e949894fcd93c617a60f18a9a835706ec0d54359a48645a47e685e906b1047e3a2811e91b7067c46d83b9179156261748324ab0f078c5455585834e337a9a2ca3913c2078c54c5317963e2bfc21a8a98a5634c5c53b47a1a68a1e8294ac78f25612f5e317929494cf299c634812718f1299e098812b19fd2906520843b14cd2f2e0938c7497872d3c5eb8bca969f2f0c5a755818aae2c12ab8d31925153b369428ecc969f2d3c5a4556fa25e118c9458ad52ad3039c92e552baa562782ab3c5d923a5559636b8a34aabf27740f38a94aabb1b6c47f5437915e4054a1b555181e6497251fc6d70aae1c0a4e1c9c303ce07a451f49c3938607944f4529f820e159488b49918aba2642842d29f15a118ae21d83b10c550e863c3873f07424212aa6c8db1805552e2148a88aa630184511552b83ce2a62a90c9e103d228e288bc5470a8a16ac88b4db59622020451c4d2d9586018454346878b721a1a682cd2d1a0a04cc6da4d6589b24d946004d2d825a04946b24cfbaa4234b40968cfaaa4304940998d8eaa37202499554f5855e0b74a3e838291d323a41e951bda37a04d4a7a522786c63b3a8decd4b026233426a8c499093646f2274c6d9270912c600c9226815713e402486a5096202ac2744d4999a6094c76842bd857a468a684cd091a9215ec6a8537f8cc64dfaa8bc661173b2e749b655138d060bd442c4b9d8cfa4cfc0398b9ca8fb18b4317947d04894556023806726f64554054550d84be3b4aa83c25b1da554166288cdca9ff4cc44278b8d90122e32a7ec1371e392c9e0a482ef0a722c9a48ac06512294826023867499fb00041194c7780ba4822633cc7719fa04ac63354d5a7764daca6a54fb9cd23354a7bc2531da503e62d186ef10b24c6407c4e5584be095c72a54f5826e319a3e2c749237e0bb43e254d58cd61dea5cec0711739533e16f8490974f19f45d354c98cc21deaa63c6611ff11f1e3a48eb8898b510426288e10f8d5266a4c8276a97f531c61a47c7898a1f1a52bc6450936329452b54b98dea3caaa5bc24d1da552ce1628e9e867f4bcc19f54afa95e57c472a54afa95e093c6e28e1aa95f32441268cbc9c2301b46074dc79c36093c72a4bc780da2f1a1a6cdd71c220d346e34dd786960d8c6eb54ada95a38c67188c9104be386aa56d4ad04b2096c66943c5948a3eac1e28a76a95b3b4412e8cbca91704ac097820698ef049c0988c769ccf090c120862d001e08922c4ce670b113ae63e194a929b9399e733825104ae3242733ce3119a6093c7334bb38ae22eca3e3ceb90f8d521e9668734a90b1f743e98b1e911719dc42c47238e46222aa40c061139519fe33b867f0f0128663ed8a18852f0a7c14b41e1a2b60782a3ec01905314dee023937aa8f7242c1d2545995124e744e8415982b20d12904c02f0109119e23394589cdb16ac2d686892411399638b81be9b9b39b4732857b1b9951de58487cf1615518605480ad0bbe2f72626c5d70f01301e6268c450af6301a98fcfd1000d463e2698568a00719bc3398e6694af12648c7492794ae4c7c49381c32005513e26984b2924f0bcc49354478246045a596c20d1e2d115e0a582ef0a7247dcacb831b08ae2cb298ec033263a210c404805d265704dc995544185c61aec90b543980b604b407b5217855a485a9a1c2750cfa0b749a1543584da287a0a0c06302815076033826d028d506e019924f18014d6e2798fd8828f010c0a3935aa81b199c15c93baa8070aac98c53ff84a24fee46e883b041905060a080a8a7cf02cc09280d4a2d70e1c89f43a1874245aa8e5c539239514b6098852ca7c70a7c06f53c3808651b2926c10308d64932883d10716154f069e093e31602108c574431d853e0c729e0caf7161610bc57550818bee17d42359080a77f4f049df8acb082e2b229e0caf7159a10ac575535da6ba4f0420c842716014f06565841d15ad4efe20c841f15d12f7e2ae855913b52b8e2ea8bde94e74e1436b86d915a1292e0c68ae2938b2714539807f14954e969ce89dd01e627429cec0e901d62b429ccca990d1e2a4a4f5c9eb0d1e27b29cbc6d7162d4e1656b86db1631354e24f8b1285470a8c6a9444d889a12425dccbb915ee10d4585538381a6278a9aecacd15ee10cc5855355813e44e29a6cb090e2e2c1a978d2f10e0d4d1638b940291e323c454889cb267707a451148f191e2276499cc1e5137d4cb64f186d913a14c9651486d91475408e81190028f371af43cd5317801a2902822c5110dae153c45141ab8f1e06ac494904497ab) (q (ReplayFast.packedGroup 6 0x26244c3907f195658ac20a845322e9058e2ec815d085a338c0c68c2d20fe057c022962b294e1dac574896715ea32ac94886912c2e23140b181bf2142240a3b5c18d0bb241fca5383bb0ed6114c0b18bab045a48ea3b5c3bb2a2a25ac4c594a1085e264a216c33902ba2a3c54683bb0d221f6c2168303151a2a24247822d1df62e04731442d951a1764a188a9b0606587461b8a88867b48d472b4339832a0ce40ae89e115e62bfc0c481bb085a0cf43e6886b259a0c0c2a581bf15aa46240748b172a162b8c4158b1121f6370219ec33906062bcc4f085d903964fe456a8b950fce03a411685f10bea21aca418d8d285e47dc2df8c510f850ce618181cb02ba1f6c19c8ae9159210c419e876b15ea06fc4f4d0a11f4d0cf62ec8b950fce53b42f8886b037e520c2a5833c8673072c1dd833908ee1dacb0981bf0b1e264e3488ede867317645ca87e729da17c40df948306710cf619c8ae9289223dc97843398e820eec731822d126a3b1c565415d87b60c0c9e983390ae2174c19e84450322440c0ae90af23a62dd42488173032a1f3436686070b1e152c4c985bf164627a4af38875951221d454d49e98cea2c7c4f08ad5087a03a45a6467593d24bec33a8ac693d32b9c33ac691078e51fa2dfc11d0ac2050219ed3d3067a2a149e99423067a19d418185bf16c22d2c4f694cb167d16fe9e99423067a0ce418186cd0a9616fa43ac6910db246d22dfca89151a2a6c21c8fa6867b0654a118303067a4fe22c7c6070d9a174c2df86a7292213cc5c88b650e66162a19ec3030672508c2e985710d9a4b34a41854b091e0cf42c78ac925f62bd22c7c3bb166e2b5c85586911cae387476f824f292232fa19ed30d0b1e0cf219cc8751706559c97e93c90672556a43ad3d3060621d44f489ed16962cfca11941329962d824f4c875037e4f4c18185c3032a508c33a89e90cea2cc243ac30310ea508c9fccb1f2c5642ac8bacb1f13c22bcc56a8a01237521d69e981bf06060654a11876bac561dac8558874a1172ac46d1c71722e921d62e1869110e92cde1dd822d086e395a3b5c76b07762bd24f4c9e91b462cdc1dd90f29b471cfc34886d90aba309a4f4c9e92116279a6c2c795202e0ff26c1c43b140535ee6d18d8d049a360a5a6cd991b0a09346bd4b3196622d845a689ef0d2215742e190d98e8253c26c5c6ef274a2ac49c2962d1b15250e2d593f890eb1cfc38b894322b117b62f680e910e92d765ae899d16c125662b390d912b24752763d449120d1ff63ea87fc9d473b1c1f08ea2ac5f1f4451d562d95ae08b457a562b8fb61f4458f4f7f95fe28bc5808acb1efe2ba2b0ec435085e2a32b0bd61308662b22b0ad613159210cc57a5613ac2610ac21c8b00ac272b2c2178ad684c308b413053b98b7e4ee2b07c5430a8a133442c494d8b862532b06d26b292557ee0ab8b6aaba32ac45428aa115462c94825476b963e2b5c54d8af50bda21bc482876aaac31f44848476ba4d61a443b5549583c62a6c5468a890fa243026d6c9cb13aa27444f189dd274a36b297bc1e31536267454a4fcd9f9a28ea3fac9d513a227847bf89e28d0b090c12087f50d0a1d4c03884f6a55b18c41a051098aba50aa501ca03087a27a2879c73f0f0e1f3c38b9109126943065c384392c1942460c492f7212142ae21e843b15913dfe5c384392ac116460128f7e867b174c2c8833c9eff006400880211efd0c8e19190f29f9b288c5148fa3218223aa6efcfcd147519d63ed94128b233facaca86750b1a004c98790aa867b174c7f595d10b2242ac0b9833d1ed52efe80c92ac96eb06443aa91431bbd2dce5b98b750d262efa986c2ab2929163e4bb81750ba6163c8f9837f06fa17d424b821b2bf24c347bf55c386fe570c1be4f7f8daa3dfaafcc3711fb2164252bc119020e295aae1c3712b85297600d8a5c94af18cc52b55f382e206b4af8c047008a0dfa904d595241206b25c2c4c722de2e1238ec71d0f3d4dee0b8937a89c701fc27155e38db229eaab8c29f01c1545e31d86410dd63d02868c07f21a14f9eaf8902ea29705d4396914b27e53af675e81aca1cf080487351198eea446207fc18d01fe077a969d0ad035a3af400d940126d218c41a291aaa523114c766523b891e398a75ec1b10bba02a4009804728012eae9a48bab2905264eaca8feb00a24b4a499c44f13263af4189893286cb48ec1b24d7388c64a426a2cd450ec235ca9e1cf271db14dee10a837ea523269cab8958aa2ff153caf14a3f8fa228fa133c2672a2d0f1612583c49aa31f6494848938fb2224a0c9cd510325236e0cc917e898b0f2c46d42bd855a131209ec13d0579375e1ae8dd69c2300bc9f342f385e638425e3c2e7178d1c8e132937a827304e49e144958e8e1c8a05cc49501710d9e1a383669a7732cc69d4893883a224a0d4c04503512e065c0936c984f1f446134b2b8fbe2caa372c4550dc93b1621c8ec48393157c0e44bd184ae2f42164c6070591043e08a8119021d422e21c908aabe34304a7555eda69209040cb90b896db11acb158b6c8133177404c4cab831a32aa865d0cb13a1579e57f8fcb15313af62278b211d79432e08a89dc96df0f4486547fd8d221ff222ec45d16dd214634587008d2b1cb42e88f9884c30eec077869500fe24344288260a13b057c0ba909d037d131605f84c488cf) (ReplayFast.packedGroup 6 0x2b14b00873f0f0e209c9e4817503021a3c55a85c70e32442a315c9e72c02060426985c7156e2b1431588391569279e030926c936b06fc55d4993904e00324b7cf2f1c9a0a84758496d8eaa06449f8896f08d225c44c3806112a525660f38a92924b1bd479c490399e6093c73e48d3826233e2443ce79049e33ba442c88719ca40e464a487598e2348412e8d6a90db2b34585843d152121966c082a71a0521466898d2b04b634ba419c2e1062d20b6189927a905710442058ada8ffb0dccafc47f58cc23eb23b5c2e305c242323a5c1cf15090c46b0a961315d104e618881388de3153c8bf86d711ea1bf2342cb2f0be6256233ac5631369188e6ea8dd706be0d246e145eda8b24e740768a94886b32e41a88c8e882710d4209433186620e7a2f4cac724162b6a2dfc5cb16dd163e9eb9019179915be38f8165284d13ee7318cad04b23812186c30d078e0eb45a5430d96820eec5a2429da0460a7209cc30d027113a6573899d15c113361aa905911c512fe34c874a88a747843c04449811657d221acd8313ce10e45014413942a27bc21b8a0a867b133445f433986fe055c1bd41eb9b8e32f20cac437075a2e7a0c1c24d193905767238efb04b233ca09cc19503d6060c09c815d0f9a124422787d11bbd0c0e36c9221219e29ea116c929202a48a20f5c1830272057418181eb1f96113c0cc90a32086124443681df0bfa180419c85ad0c2e152c89a84530e7a08b419e83d10b96524a19cc3a705f601b47f89143023613343098540845b275c4f189bf13a227841e8892483d708b40f5833d00f60ce480887e92b52175c3a69225037e1e04389868b03c64bdcab5856115250cf651d8a29145e4c94236920a83d7275c4f189d103d64cb490587e92b52175c3a6892d0a961e0447d8850845b111424887e903d608b40f583398bd24d1439f85cb07a2078c54486910db213ea116ca3b1452288c7e68a39087a09e48a38fa7254228cc2a591a083d7272c4f189bf13c22f844e8418393e204e60ca8183027207ac4ea830315ea1f445748ac92c2e1b644ff918683d705740c1813906720c0c1dc841303d61f34b158491226a350c11685f10bae520c3e6843500f63974650937f015a397c90d84e883d7584c0f587e9067a3dfa0f5c3b9092207ac1168d42867b0ee4224822d067a07aa224cad70ffa2b5219ec3b9045a123c19e4339937e28bc5168a3b2c5e43e449688fb06064c949cd413983060574181833902722bd456487d10db212fc22484910fd22bcc93583d10b961a4427dc4fb22f112fea4a89d482730ce420984491bee57b424887cd0fd21fd41dc813915ae2b543a285cb0d22442209cc07b077208b48608ca1163e04e42e58d23026a5832209c3b9292a272c4f1956113a10ce64df8a2d147628a4b17816301ce03a46fb8a228307057418187e709221054a11907f03060ce44ea81e315190ce6a1187e7092210540c1907f07720ce411681eb0fce41fc3ed93450bae48dcaf58e5c83d707ac731433993a2078c54441eb8d0a4d046f241838fce41fc4df8a2f145a288c5148189037617b40748a3903a244d441685f510c646fc36794ea82c710e436c93e682bb06540ae87e90922058c222955282c7057489a85f10fd20c0c2ef948309221054ad49011033e0a7c23c8163030611dc6a181cb19c630b4525804501ce050457184ff11a633743bd834706ee1cf438981eb1066221420987d10671104e57a8b19270a53ac4328b46867339bc209878d0f3e245c430903124322bd49c294ea8307058c0ae91350be21fa418185df2906124420a9011037e15acad4854b0bea2cf483f90e50e924f1c8df923719761a948528ae32b46499c7cd959503060afc0678339097e2a245468a95045a03b46c444bf8c1a4e946c484bf15922b2ca8f8ad0897f08b4574951915dd0ce64eb89cb13ba1e340dd84be82c705743f48303092240440df95a9226a4f4c67585f10bbe520c0b18a89151a2a6c36c833882c717c42ef9483086a2efc20a85f70bea058c311858f0f0e1bc40af81710b7e19d456487450fa226743d78ad1125215bc7c59243159d19d607487d10ce91bc6abf85df2242568ca3083570de240ac8cd821b11ca51c415f467582e216fc6bd82ab269d163eb168ad701d2163a311d57f2702177c0d68c51036a05c4a71818f0056548c311458f8a96177c03b858f29c61e04389868b09fe4014589458f8be2177ca4185f30b6e44840b885bf1b1636249bf854882c7058c2c786750fa235ec0748ac920962b1a33ace0f285e16fc5b581ac8b1f2bd4b168ae7075a1c7c72e8e61201a4a4a21ac9d513a2278c9968339845a1f44742937f1d05058e2ef92090ef61df41398c5082bb06540b1815d06060ce421a845108a7278457f8b1f15aa58ac2164435a86212443e689e115fe2c7c56a842d9402482a19cc163060605742169619037e10b422893c9067210540af88c50f1a58ac84e962b15ce123c1e384091db110b621a9431085a0ce221ad58f214627ea216c4910f9a50c49e4815f086a21d454d854b11e610b221ad4312ace4f24022815f08a610d446281bf0d9a163c0ba854b0b7e19d2229c78d09221f34a1893c915ae10c4229909d15cd114e1e38d96885b1b340df4339a792057c5808acb12da24044798a8f037e10f44f44163832a176419c81631532)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18cc362811f060604643f390832a4a399449f8467132215844db449981be0c0cb1289b081bf14b418196270c661904361864506061cc408c8017093612640128139023e3cb430a82991d5e0a946b792eb01bd185631986410d86192430a8a57210514b632283030c661cc400b86410d861dac3bc86dd02723d8c3f390832a4a14b23bcc119093615847c082ef1e811dae31983030232125c3b586dd29ae46bc13a899a8ed718cc32086c30c8a0c0c3988017004a04e408f82991e5a3abc1528d6f1ec6037c3f390828dbb0c0c4d889af097a26aa365c303131118ae18180170052009400f89890e2e5022218c139023e18cc00b8641004a35c47978431054a08949208eb088cf0c0c24b89bb127e034c9e74303860604642b290830fc6560a181c303129224ec23385e383d225d2233c303286618cc09c80170c560894181802902f606fc23385e32a2e152c320811f02321b1413893bb0fd22b8c3bd871316fa253cae388b28c57190409c8025002e036c31985148c2b04e400b802501b618cc296c3070a59178e09c86410c66185436285e28c2b04e400b8633060e08922f1c017004a036c218452d844a10c228ac6cb0861119e0128139023248343f28749002e036c32086330d8a10c418b842b84e23132181c42b060604e408c86410c7618cc3f486cb15c610c4a6a8ba92a090c0e1818975081a005c012801f275600a497a83ab0c8218cc3618ed2860725d42ef81192756125c00b8029004a18cc00f893b25ea25949f9855d0fbe119c4c6842323761e1c494892d115e405447d91cf0f3e4e6c383811f06061b643458c51224225848d78301268d119e6df81e712a910c63208025057e1dac14c442b802e009406e441b97a6127c5e743a1839e48ca15fc2bf1a62047a1c5c1f503f20e2a19dc32f06f6116419d946f23310bf62068ed885eb1d3448d4181a8d24b9c14c411f8302289c17e8abb023e4d820aad053065e0bd41cf411f85fa2aec0aa811f07422adc20f84172c090e8617e8abb02aa047c7e595bb16a50bf60aa811f05fa2a1c1d08ac52c060e84562811f05fa2a1cb03815487430bf483f8a8685fb055420a82fd28622b1217ec11f05fa05520c0c155023e060456283a11576106c54382fd887a0bf220dc41518d656b44998310874306045628155084610a420e8ab7150e3f2c55c418182aa060454383a11576108420d8ab71572429c3f18d2c87430604543815507422ae442a8ab7085610dc559442b8616047a1d0c181150e055408f843105fb0c2c559418182aa105408f8c6b2bc22ae4559842b08322adc4168aba82ab0bf40aa811f104e12ac3f481812b522b0493186c90aca127c7a68abf23be290c28a87791589055617e8155157e2aec08f88270742159c55e86c90a2a2b143f187491e5e101c2068ab9156a52a482e86cf08cd145682486d708cd0e860aa8abf0742209c29685150dae1f8c562452d82aa0e8441385150d921f8c7a98f3505da1bba233c8ff158105561d08abb023e209c2b28467158614543f18ac50a5a289c0aa8ab30b4355642a8452d823e179c4cb45158d923d52233c11f0bce264c54343a18ab20602181c7132229047e08f82fd85fa2b0a08fc11f157603843f489cf104e060496686c9136a35c48c588d285fb5644181411f88f2047c17e8ac516a22a1c1ba831885fb273c17e8ab9083a101c1d08ac308ce1454559446785fa2ae44e7882708590e869f7830285fb2d4454382fd1f962ada17ec9cf2a6a2d44543811f139e178c90a411f939e047c55d82fd023e2aec1d08ab3139e25744ad84670a5a11ac0f49515144d14b655d87eb0a2b055490a446787422acc4a58ac5157e26744e7411f957e273c08f907f158a0604269928d2bfe2b0a08fc3a115662afc4e7811f089b1154a18411f830212ec54380eb158a047c9468ac2823f2b140c08a8708f2209c3f49011089a26d455b89ad0b82062408f43a18742289c2338ac5139e56d44e7907f21890e862338ac505822afc413852d074241fc863853715862aec55c8ab70a2a0c0a296c467158a2afc4e780ed05822a1c08e81e7139e209c55d94ed0fce06044da80e10a5a341a233cabf139e119c2aa818088cf1e1c0c089cf08ce289c36e80ed104e12ec84390470e7e2a1c1d08ac288cf1b7407688270f0e06042aa9087104e078c54387870b421d1462b9609156d0e864e780ed104e0e8455d93d320d22e6455c8ac5156e1e3c36e874521f2421c4968abd10c644dc7628a9c8743273c413818109a6155425d8fdb158a109c3c38c5686072b041d086070eb615c40c092cd0d9a152c18184ab15761fac29e8ab90d1e2caa181c303139d0e8656083030eb634b455d84ab139d0c0e2338a870c2a048c303818d287a0c0c5ca895b20ae0c62181c6150d9a152c303818d287a1d6c9e283a1157624040c0882712b62b1493592910d1e0c0c55943a18302171c2698607031a50f42e68ac5178a05d41d08ab48c2b060430a94ed218a289a30aca270eb64b343f58ac502461b3426985690abe1a3c23388270e7e0c0c559861512564614367925f150d1856413868f0abe1cfc1818ab311ae16fc1838a9c88cf018455d81cb0246173430388270c5620e43f3845128d6215442586152266563c3c891f708ce2acc0748daf08622ae2233c467194a1cbc5cb48398c56) (ReplayFast.packedGroup 6 0x57c88d95e9056a2aa42a5856522d2144455542b59e8a2aa2120c313027206b48908241044a4dac33585ff035a052c0df8313061603fc67193c910d61f9c5288182848306b48e3831301fe04e408f8b710d4e2abc3fb910e8307422c55740ff8272191c07f85df22c606b418591390496090462881830d9206560f581948547380c1298c9883d707ac663824d195107ae12c824f1cb9065664c8e0304a638920c1d1990a2503fe323830b049603fc3e681830366559c2ec959f29061a9c31d8ca683073a1c0c1813904963ef4323830b044a199c9d895671cce065472e83a31df106560ca825f04a639e20cac63b19dd060e12581392ada1984590822481ff191c185824b027206545908b6501fe1a9c5c085dd213e16e415a9377030607ac6e28c91049a328a0f5c24b027207ac12c8253283e380a0f5c24b0272047c0f582a7283e32620f5cc61049a318a0c1c24b03d60a8c0c18c64856b0524a0842a38496060c68b824f1a45060e09c811f054e507c71240ff8306123c0ca86470616092c09c811f05e20a8c31182b504ae09747188e1d1bf607f407f85e31a2e0a94a3194f51c0d178e09d85e325de35e215acc8f197a0a841538caf18ca0ad4a31462385460bc40c1848f032a191c1258139023e0e3412f825b04aa324464481fd01fe3264a7a8c8b054a318409d814918e6257c97742a385e2060c2478647032a06b46288b210616092c09c82250546199c311825f04aa32a2311ce5d0747095c66342f1832a2c84323824b02720bc465382250cce39e467782531df10bc6185824b07460bc412043a38c8e559a186ce4305423aa2151c3712ac6399a0c1c1951642191c185824b0272060c11286670cc23d6c09c824b0616065432381831f7a2c841128661276218ea0cac2a30c8e0c2c1258139023e41340c1848f074638c410281951da2096466941958272092c826819516e50a8e15181490746191c4af83a30c760c32151c3a3061a191c09c811f0c920a8c247863b032b191c0d6830b049604e43b793b121d21e0c3118bb50d921a44a318b45032a0e32324c24b02723ef45db90db276618ea151c24b10ea0a8c24d82a7193a383412b94f51c090e8e125911b0d4d0c36323830b049604e408f8649061a0e8c96f8e468747080c75582b51eb50c36323830b049604e408f904d061a0a841d1825928c60ad474a43a399de0ad465a430d802e0d4c2478647035a012c07d813904964134628813b1c4638ec6bf81cf061a06448e983a30ba64b3a324c24b0272047c826910f0c920a941538e09192e388ca7a82531c01191e31986468ceb19d412d90068ceb37f412a8e1a8c93092c6a68d1d1a7a0a84126885129ea3492323c09f029605141258b7109561a9c8b886471e9e359c28f8f468c8f027c5b8863a8933126478e46459e9e39d412a8ef08c83005c6c241838496060c5c0815d82ba190412d825d199919068718e2a8c77092c3fb869316210bc62ec9162848b0bc4122463382721b22315d48528ed0eb61d683c71791188e471834706aa3dac4d08139140d032e1a388e306aa055c065817887db396c15f40cb81964ed400b834706a6238c1aa8157031e3a3c01540cb802e0d1c1a988e306aa055c0c7802b099a3dac3cb83ed0c4640b400b85b50c0a41dc06582be8c47238c1a38355201a3daa1f6c01706a60fb480b818f260d01ae00b85b500d6405c5ad802a8c2b29147d58b888bff177c3bf41d3a516268c0e98f768bdf1a0cac445e38292051428385e3056e3ef22f1c149028a388c6088e210baa178c17486f71c4d178e343850a89f70adc131936e830713ec2f182530305178e666824f1c5514b600b86c70d8a190c3578c2e8a2b04e416f86c9057d0a8e28a82a10545145671c82a51a41126e7268f2f054e35c224cce3f054e358a24bc1a3034e317a218c4d717a10e8633883a0804f09ac5ce401d804e0054011801d128a10c497a4467884e43fc2a84431a7e2261a1d4c75503fa0804234819907510d4e24c835312c607ec1008015004e05e44a283c11ba90d4e21889630932125c0ff83530fc6261c030896d12a6259cac5859b12d50d4e4b192cd06a5037606e82be86a707ec0138015040205fc2338352892f07ec100849b12c6125c6ea449b92c6126c24bc20103f60d54a58849721fa4fc44b3449b83f608041a6c6230699125e4b18497093310c44b8449783f608041aa87131316103480d44678c8e18d439c44318c8e07ec01380150c6a08044b18431259a2dac39c83528863258c32381fb0c6a08043f4873306a906d65ee81b4860718b495c4119802e07fc90f40e18bfe2b1a06fd2f321be3ca411240db81a61b240708d4e8053052415f4025801e06349e9950902e22c8475e401f95e62bfc87c8b1e802f18cc31d8303002e007c35086410d861b2c08c897d0aca3e9200fc01f060619d408c4017803e0c0c98180171292178c49d40178272007c24b80170c82009431984ab2c46036c28a401f803e037c32283030c661cc431d862b13121f8401486a125f23d72014c01f15c6046200fc3030232125c00f94a5133609d4a6b401f8c6604648d7897d0f9a0c0c00b8029004a007c315898929e6502206fc0df0932399423381390c8218cc3628303023210c42f385ee886304e408f83032a4a24fc21880d30f3a353a233c1390c82)) (q (ReplayFast.packedGroup 6 0xfd61fa879a979311648294bc599aa33dc3ce8cf88ab7156c6e74bbf9f0629749404bb7879a0f2c51c4bb5976a552c56b4bb5884a109c54d48c5a20223125d7c1e9145118a6653862903d6095c12f8dfa8c5307ac6538c8f04aa32221e2c3c51f190ca613a813f0635002e7e88867064e0ca4005862905092eae05d806d00552e7e34283fe97330eac579433b8cee0cea3e3c9af0f8d2e5e3a685fe8c2b0f0c1e08a38878b0d1c1e286148157197c05546dd8e921b749614b91872a522250bc9df093e285a5c2d24f1ed12e0e01690ec970305b40154563813e177c2b18b84947f155c8d98a3e96eb1b042194b73945607a44e94b6f806608221d7d0f714622b741d78aea96cb2c4c36b8b0c96c31b2c0ec4b5195d62c2c5188add26222bda4aec40f08162bda2e8c5d10ad91cae8cc872b06f5212e495887310951ff62e8872d16a20df41bf869f0ff90a7e14f895c92370a7c48d43ed853e0fb206fc29f01bd2d6e14f8d7281b70a7c06d452d853e14b25a9c29f25bd20ce14f883283030a7c0c04b51853e570a2c8c29f25a5047e2c8811e969b0a7c82641398272047a1b2c29f06c92d2e14f95a6968f0a7c84740f9853e03e25a2c29f28f92d0614f94d4966f0a7c9c74b33853e3ae23e3c29f0f8d2cc614f9368964f0a7c9b74b25853e2c9a493c29f124d2c8e14f8bb696430a7c9574ac5853e4602071c29f01c52b0e14f92129583466c08f4abfa91e047a55ed4e9023d2aee86a811e95730a7c8194ab7853e38b255ac29f2c452ace14f8e7a953b0a7c79e4969853e25a2543c29f26e5100614f84008fe31fc408f4a7d853e3bb252fc29f20e50a1e14f828690a70a7c4294a57853e404a529c29f2775294614f95d8949b0a7c88e4a4b853e4eba513c29f24e127f614f89fc9417346c08f4a07853e55b2501c29f25c5280614f92048cf30a7c33c49fb853e53724f4c29f2a1d168e14f85a293cf49dc08f47698ed2047a4e7c29f28a526f69d0811e93770a7c9b549b7853e4d7a4dac29f26e926c614f92dc935f0a7c96d49ad853e396a4d5c29f2631266e14f91a2932f0a7c96b4993853e4b424c8c29f22f5263614f924a8d6f0a7c35b498b853e44f24c4c29f21bd25f614f903e92eb0a7c7de496d853e3eda4b3c29f1f69259614f8fe492c70a7c7d94961853e3e5a15cc2b9023d086e10d811e84530a7c11442b7856e047a15dc2bb023d0aae155811e855f0abc08f42ad855a047a146c28d023d0a3e147811e8427084c08f4223853e088a112c29f0449088614f8220862b0a7c18a4317853e0c5a14ac29f05290c6614f8318860b0c1408f429b853e0a6a14cc29f0531087610e811e861f0c3c08f43018602047a144c289023d035e06b811e81b3036408f428b8516047a4afd0e1023d2576091811f081e036a35cc1990d71256e11f8648888b1114829484b88464a0a364c45928b50096364802510a9043e087846f1095255623590b0918f1e1c20688c6821f063483381b1089205ac0878953a0da00aa4a7c40b14e12526197837a927f3b4c3b08f24927735746b7857b1a2124ce6a48dcc9237492c33593690359242e1cf945106e232ca480c44520a63f2485a48ff9fda4c7a469c253265122ce6f58f170af63cb243fc40b14bd1aee9b2820e86771aec2194017802e0cea372c0170dc9044e00b811290eb005c9644855802e4a42428c01727d5212e00b8caa9073005c997482d802e3b32413c0171cd9078600b81e08fcb005c6174797802e2eba0dbc017036d1de600b887e8edf005c8ff4177802e05da3b5c01720d51ce600b8c288e67005c8a44725802e2cca29dc0170a75040600b81008e03005ca8a46dd802e566a365c01722b51b2600b93048d8f005c48546c5802e46e2343c01725311a1600b901681f7005c07d450d802e1432325c01723f1192600b87248c8f005c8444623802e41922f1c0171f25144e00b8f90887b005c7ca4433802e192a015c01700550bc666a8241834e3b4a0c1ca4d14fa1a4c529408186260c2c09c80810482060c17885650bce56a4353863b2c561b247a78f5b091e3ce4219843d159e3e9456a44338ab22a4a178c30b0dde060c1208081062612ac0df81390d920bc43f495cb159e26f456842f18dde1a9c31d962b1eae1b6417843a3abce2bca178cacf210a2b520c1c08106260c2c54f86d904822aa425581bf11fe2aac2b285e72b522a1421e818284830204189830b095606fc07f813924c6159c3e687e90d921a143778241153e060c219958c8483090451c8a350f0e1a44378424184823bc47a983d1272d090612083d121e5020618984ab01fe04e451d8ab10102498c2b387e90d922c7c34283d11632153c7784081895606fc07f8a3b0b8a0c4c558830b162602043498d530ab2139445390fb115e23e429087010e0e143c36793850f9a1594907861c856b28945508b2508221e8a120c54f162d03fe18984ab002e0ad407f8ab112ae06fc1208139223654541858aa90d9257a45428a9f087a3cca120c2b501fe04e417893d3088a1b241208b212ba10bc620a82f1056a03fc2559553030606fa178c2b5091e21ac0a5830b185a11da15ac0ff223612ac3f38b95037e21ac9e585f50296307c3e181ad0d9e057c55495af1555090607f8313095606fc1208149223657a415a4241895606fc18980ff0482) (q (ReplayFast.packedGroup 6 0x1bdc7af482b818a168c0e9892729311a663ad81391bee1a647858d4f1b4e073c09389ea8d33219434c8d59039e4e6234cc12713b519e66248bff054e304a14ac13903021f9c040953b052a26c45504295827206043f38081062e54ec247875b0cf2168c2008297150e0a544b4863f221e1a3c3b0869928d23cb443f882b25e6559c0c88269074e16cc2db83d30a9218444b7ca1d093120ae415813890ff4b9c471837f14191a662b8860707a519e609c81810fce0204a9d8aa083031d6c09c818124c60204185831328461a9ca9d8699150e19e20c0c1392a76060233cc30d0ec625ba0c0c181027255c4a6782be83031d6c09c831715be55c434c849b04ea1d7c0c090d718a217d4b15942313621f0a0c0c139062e55c434c827509362b8409c875b0cf2508ca768297052a0604973862f0c7e3cb44d08a2706f22df443f4ae18eb658aa1f7c5a307de0f4a56fc139154355c415f430d861a3c92540cc6f04a6349a522c127026231f24fdc9fb1ad234f43af8d6a93f735143ae8bb08d3327ec34c488389d21a34152888283031cd40c08f9c93f7126c88787630d3b34fc1538e248d33126c88787631da51a3669f8d670ec635c2274d3c31e4e3b443ae8ed687b354ecab895c71a9d0f4e2d189fb1fa60a520f8d53b050e13a456e831308f209ac1388275049607c48f183d307b233547698e331cd23cb401781a7026201749b3941887b30a9c34c8c9887a711e46378d1f1a7e349c6b781a72832210443e83d307b20e1c3af8d59091e126a0f8c2870496134c34e8a4503e231bc68f8d3f1a4e00cc0d3805d010e200c403883d10fa296c1e98d6f070a3f8c69b41f1854e389464c8e03034e04c463b868d03e1291666a8d4f0d3304c44e944e9850e09c434d869915ba0a1c1a987e9060e54ec24d82bf09d213be3e88ae689d31fa4a1189af0fc90a1e5408ab715420a1c27489b702961fa418b8515092113a6ad48adc850f2a845408ab729221a9ca4b86cd0baa13bc14393b90c3a185c15f85f312fa150c0708a450fce020427489d2948b0c745de8bbb013e291477f4aa195022adca9d82bf221e2a8418e831502960b8caba84990dee39241538d6c95432a0455b82bf15421fa45b8849105be0c5a550caa10d222b9256cc0ad00ce55ec9e4824695170c5418b942301012a0656c8a8b15ba2a845408a2b1056508c04083171066274c16f928b2b0d2a065408c8314552a065918a81295e52b416e933e95bb038456e4ad981c22b7454580ff062e0b745a6949b032a2a82545ca8b169a2b62545ca8b15b354ec15f4a8b93262c8c5be8a2a916f21946d346f38442088c00992ac8d8f096c70145e9964218c47b543e38d8e43d4015435b824655c216dc6b5200103863ef82db15160f8c16d8a8b116e17a41ad80e10dce2b8416d8a8b08f21f8c3798adb201206ec627925881c30b6c54580e1116f4c5457240e1916e0d6c2eb87e3246e3cbc62e840f061e520c0708e82916f0d6c16d8a8b116e2b943f18df1287522de16d9315151517a61ad802d05b62a2c23c800d15ca14be3f191be86b70b6c545835b00c22b921adc2db1516079c1ad8ad90a5e0b6c54581e513a64d54515435b8a5e0d6c57382db15160d4c9c9892d11f6079c0f289d314564f742b18ae08a5f0b6c54583e315ce14bc36786d90dae2b1c94f8ae08a5f2b7c573878706b60b6c54584290f6224b447d83af8ab21c0a1adc7d915cd0b6e1ad82db16e6179c2a78ae085b70b6c57085e706b62dca16dc7df0a5e0b6c23c835b075e2b6436786d70db62b9c56389a708d62b6c2c08e528a5f144416d8ad90e0623d447b88b72062405429793930ea2039c573859315b50d6e0c6835b158e17a44e985e715c21f7c92e86db0a9e039c381920303b223d456d81b90f1a49fa2f4c35b158e0b6c56c841f0bd22b9c8638adb0b021f7c8ec8ae10aba498459589230d16226cb0d848d15420edc39d8fdb15c917a656387d9205e24b447d8ac70db254ca1add5b315b60b6c56c835b2a222b9a1adc35312a90b6e1ad89d3183e06647e581df15b6039c16d811515c2155c2f48ae70fb21074aef86d7280917a65c187cd0332307c0ed860323261b3c0ef82db06b6274c08a852315c10b6e16d8ae706b614dc5b942db9f962b6c56384190332307c0ef80e7250a1f642f486d9125a218c16d822b23a10d6e60f819906b62b9c3ec8fcb15b610743c795bb03be2b1c073810525b22b821adc19920fa00b48c98755183e066456d95bb158e10642c081df06b64b0474e827b061d307e234845b08ca2b9c3ec8adb2a9217a207dc09301f5005e3a6801688cf1f4c233442d8fa210b22f6c1230bd921b65da886c899b0d1c2664c118abe4342271c55309c52e661e18b988d93066c364479784aa45aa0aac45902a90ea61d487968e1f03fc00643f58e1e0fd2601c0412a052eae0fe8baa867707fc19d413d809a04f25d6cee306a529de873835294db45441a9438b84021c3421940b9871602e2493c0c5124d08ee11d91549497439c5254a21893e5882504cbad144227b40798a08898b17d46ee43d5aa9a29b460184c514ed08c61ea82308b2b1a2c2ca4be1962a15545874bdd80ea00aa5e9c1e913992f46471835502fa055c9534bcf881a2a9a5e6c251207527d66e88e911d3527164fa89c48f373b4c74b82a11c49) (ReplayFast.packedGroup 6 0xdc40ab91d302f1087e0ac848f0272087c1fb83710bd1087e3f380250622123c0ac8139042a0c4cab892e8842b04e4012831704071f9c0404183830628320acc025027205641898a8b1369056609c8025062e09bc1598fc904f2080c2478159073e51448e98215043e2df4ae382a910ba1f9c4308a29137e288c4758a3a843f01441b88b62842b3f2c4b441598272009413c82030f9a056436789ad00221f9c3f480f90dde4f342a586130c221a1c1148d95037e1c0c47b885f0552087cae441b59ace1d846b741598272123c0128fc905660ac418b815904de1f9c3f482a3036a331c69f82151dc10a8e7388ca91a4e08560988412836b0ac409c82152b9206d43438fd9156a06fc10fc0d3097a276a10acd6d1ab20b441c38ac882b307ec4b492851302070c0ac8180836b04746d685ed148a340a032c9331caa01920c0cf7713021b2a0acc21506c90096012854b0e460c1c185848f0f9a1f9c3f48159139a1b344ef818113c243cc4f1418193c21b344ef86910b861c5c1dd83c707a225ec50889c9142a242c14a41598aba0092032ccd3197a09546514025827254ec1838139030205640da8065123657cc11286611646087c032818102b206d45918139060e246caf982250cc207ec0128723091e242c18582e105460ad479c8ef91cf236dc1c381cf15190ad618682551dc20ad46cf430d9ce2362415ac127039e272a10fc72302720a8c5068069054a087a151cd671a7e09546934287987a095460c421f9ca2095474b40699da60954734406582720c2c1838723030205640da848f00ca55c40344065860e0c2ca9f806480d301a4a7d821f054a04c45228833196d087e4df8b7d06e20e7c4ea83b9135101a65408d3e80cb06040ac81b502720c1c4ba87230616123c0238b31137602b4052806500c601a4316862f0c6219ac32284fd0fce1fa455a8561037e1d4c374857505fe16f414d89010eb106d6183813916a62adc52f8287082228720acc307030204e44ba8159169a1f9c55a81bf056a2ac20acc1b5060e04e44ba81fb0e460c2c24781590fce1fa455a830d138221540088047009a087c1cf837d132251a414d8b7d25d2295424c8a46843f07ec183830b02b2270442a804d008e00442479285027225d455a81bf0e4606d43f3830d06e6087c1518333068a18fc14d8b7d25d2295424cc42f14910cce896923f05de20cc4fa8b7d0e96293c52a430d83f601441b8882d073e26a44f941598fd20c1c09c891b2be60894318862d061607ec391848f12162a8c0da87e70bb21d644d48371035a50540ac8915066a00acab8829103d734fc76982a51d2d06d61838139061a2d3419981eb07020c1c09c8975091e1f3448d91f32be60df44c4815f02d618b43188661037e1f9c3f485d9155e1d64a33891b03f60fdc148802b031e286c0da433383d60e0418381fb0e460c2c24781390de625941b8830d035a4484af98b31137617fc3188aaf02b20cd48f7818f00560a44ab892e9070e39e43b08e8082b305642c8430d83d60c1c3f48aaf077a28920f5c3070e46123c0f582a3860e0c2c09c8aa3043e2d341108223002618c41a18fcb1381087e391848f060e07ec185890b0666087c41689c0843f07ec183830b0272087c4e093012086066417788330c02180c3ab8b7483d70e7c55141958b6a16c42bb8bdc83030c1c3f48181052a2aba0c0c30b02720604ab88498830304e4391830703021fa40ca862903d629f48874195a92206520f5c68b0cea18a41518a7d0d390606391830702721e6c41487e9030207aca48830c83031fa409c879b060e0604557430d861a0a8e12a86c683d71e6c0f582a290533c7475382a11c7d1c8e24786330fce1fa439182e705d20b74183830b02722c8c15f92e912ea2e9c4148f8525124ec40ef89c1143a27ac34895c9210227b250ecf252a1a3352414c2bf027220a4112805116fa06b45b8482982720afc4ba8ab50c5a19ac50e8a8716e22df40af882900a24e8a414d2e907ee3a2441492e113d635325b8c18313d60f625aecd63054a3a9a591c30b15c355c409c49ed96ba27b2391c2e705ba0c1c1858139154204e44ba8723169a2cc44dd8ab512364994316957126a24ba448093c902be2834414d3170d2220a40e78d9f0ec236ea56cc66700a20892543c5d915b206cc62895671d81287698081df032e091a506cf2513d73aa41528d66924f3a5476882a5054234f435f8e22852b04e40c082950fce54ec040957110fd0a56493818102720a5409c82bd0c661e6a4b7c2950271249e0c081390c6621fe34e8ed28e973b541528d40852b0204ab841818eb604e40c087e7091e54ec0408865060e55c415f82e105ba0b8c3a58691078e0f4443f910f050e571c5d281bf224a1c5c14a474b827255c455889cd133a034c5558d591a06497c3a5487f9a3e0934693486583021f9c040813903e254ecab882bf0d0e1bbc53986999ada3cac1538e488d0f168c2b084c701f2150214ace4b1ade0a9c79641f183020a543ad8bd702721f9c040831704ea54ecab882bf0b4625f414c80110d32583c30991450d0e4ed444588bf0b7216c44a194a3184250fc47181f08d0f45cc8eb86870a911a662b4896e852b04e40c087e701020c5ca9d848f0eb60a54ab882bf221e1a3c3b086790d3226ac4be86bd1056181c30894690932)))) (q (q (ReplayFast.packedGroup 6 0x3340fd85fd0aee16c42da85650a920c6c17082eb022a044c1fe8757008e01445e19417138e2fa2066c8a117fd01362f885a9009a04f430b404d8b6616d415c804d15b2098c4e78371074a0144a0681fb0bf616c42d480cd01a202c403a8bd9169627f40ac87cb02fd0136a068667043a52fc026827304fe2fda139c571007e04f423d8c390aba277a026d40d057207ec2fc85770b6209cc026813d08f60c6414382a90226150a154c03f0ae211ec4ef800b17c10a1e60481a51f8909cea0694bf281a199c13f8496843b5034a0b803f0ae228da09ec2b90cce002c2fc85b1029204f452b8dda807f517401f41958ae215dc0d9817a82ff17f42bb85b506321ccc5e141598b6216cc2da85a918860a945fc40758bfa17e403a40d184c609c415c85b10b6615cc4d88688819b0ae44e783710bfa17ec15983fe80eb03340ca403f807e15c40058fd700ea1c542ba40bf95660ada03ac5710aee01441b8817e807f30cc61e857100163f5c62a80750b6616d401f80b11f920e9460c83852aad00fe6248c33187a15c40058fd718aa17f42fd8279007e0f841ff8139090a106a03ac159056e01340fd85fd0bf615dc2d885b507fe03447e480bf0c5e00ac529885300e9056615b821d131a16cc2d4929d0efe09cc05882b70ae230cc6248c5b07c2103c3ce8bd502b2317210ec27301624a742b8800b1fae0a1ca0b8c55187a302c6198c5917de135c0d2821d07c229ba143c2b7293e0df44cb4273856e01340fd8fc9017e237c200862f14a6065210ed29d0ae2002c7eb85b30b6a30d46038c451862311c335949f09f6505c5f394bf074a305c26b838514d103462fe85fb07fe0fec16f9216807f0ac4624400b880a09cc01f821d0426002c1b8805103f617f42fd85b30b6a0adc15582b901620ffc0688287074a312461e8c3317fe30641f0838516f2228412984ff17dd0a1e2b885770b5219f44fc82e91c8a4db48e9817a81a300fc15c80d10b6216a42818509029609cc005803f0bfa0aac15b8213027201440fd85f90aee019c01580cd05ce0c6a01fc27300160dc41bb85b10b520a1c284940d04e6002c1bb8371050e00fc62480d105623f2405842878cc2292a068c273001630f41b88c3318320e142d985b5074a0ddc2d885a90a121dfc50d8c5904de0a1c5bf403f8b6216a494e82d0801717f401f85b500163e3c2d485b10a0a14242d9827101a20c745ec82a885630a945ff40d1804a2cd201fc27304260ac4005d40d01a219ac529800b055602c2005c27301a2084c624837328ca17ec2fe827907fe0d1c16a8bf517ee2fc45fd83e1007e04e400542d598aa17f42fd827907fe04e41a3803b181630f461983e100172bdc55283cb0766549c005881e81a303442d885a9253a0adc168c509028a55c2068c5a90b620344284827128ba0b0c158427f87060ae415280b081a3503413982c3042604e426985710aea2c1c5ff8c4918aa316c450840700761954253814b113e0aac4ef8fd1063602c406882c104fd0b0e2ba8571160e103c62442a983b20aa215ad417056a2b741618c0d06be30fa161c36106da301215ac571180e21e2139c5710aee43742d885a904e614245038271056317c42fe81390b5216c428285fb0bf216d4a0b82a91346076417588768553159c47842738bfa16c42da85a9008e09cc4cb826f0a0604e40a5941528da076447842a384e21e02118c0e114c1087e06989d2842b0b8c42c42038406320c54142038406085437a8d3d092e2a0a10acd411a52357c69c8497070a4af2101c2a518fe571a0f8c1312659074eab28a3a83031f048fe417982ea4fa2012c203004904766c98d910dee363a012cae1027254ec0ac813902f2060415f887f004a123c3f387e90c22074c0f8811d0d0e08520f8c139116e21940f88f851411074e2d18969130225840e94215830218443f48159057e04e40128317091e19e41e9821512fa1af45eb882a842b04e401281590302184415f867907a605e424787e910fe4a2c0f8c13903e257246ac8d030d32073c16a8b3e82f3056415f813910fe009418b824b091e11e44d589ad0fce1fa4377951311161a1c13b910f03e212c4ae4819f1a3e349c6a78d591a060d7402f81788303056415f8139030200943f380f8830304e40128159057e168c24781810a8a1a643f38a728303168c0ff89e9018a53940c08f77001e16e42a08c0e836b136426a8d5a82f30e1c474879682b3517410a826304de09c4189824b02b2123c09c817916fa2634028823105e204e410f81b5034e33da118d5851dc106d609c8479043e069c0da8cb7058632a210fce5d1d2e331c77c82a51a7e266c1518d9e836b069c1b08cef19521d841c38671046105e610a826f062605e40d681b5043e0aa410a826f02f206b40ac82b1027106d6154821504de05e40d68159027206d4158c965091e0fdc7448a2e836b08541378179035a09c41898159091e04e4ab895c7036a4a848a68fd5127606fa0dac7e903690aa610a826f02f206b4131827106260564247839f055211141b9848f28a23e640dac1392b8e55c46a78d3f036a253a154c179055204e4526821504c6123c1cf81590cd61c344b392a127590aa610a826f02f206b4189821e854704ac1d0421f827255c4ae383d91a7e28ac1b08d6e82f30854131826f091e014410f839f28a2) (ReplayFast.packedGroup 6 0xbf63ef82fc86230d4c015930f0e9a1b220c0c4d70ce2060434b40c981923e7a186c6f51c850bc6427881d266d0b56203889285a33c242428ede8593153c58242c38a9e29d215ec5571529043e2ec810e856b1984112805122250ac608992808553103c58441c18e9a3132084c1c10212076212bc2571bf10a1e63282a5195d09fe3cd8b2703d509ee13d8e4f049e32d213dc25d04a2327a139c2e1057d095612a83bf07860eac5bf4255875a2e241d88b7a847302b44e282068433391c70282571939060e12a825f1911060626b88ef1012034c63b40ff8ca2193c7a540e38df63cba032c6332846113407f80e300ca16dc83f813900522b7c4b689e9057a26c42a488b7052a282207fd423089a01942d6813901c655c43aa874f0b6e41fc01492cd019a186430e8fd5030217cc07f827104de142462885690a9250bc707817b047103fe18b813881c701942d6874f027200a493180ff09560c4c18594230c3a18cc528814b01c6060c5e28db5155d060ea348731052e19ac15f40e3827201942d6861d14a218642f987550e9e00a406681810f7e18cc93183130d4e508c139830b052a26d436088830cd6191a032c02900ca086493183130d4e18cc0c182950cd6038a0c1c0650c5a0864185831313e2090c319926300521a9c0c1827b0cd60afc0a28629155d09ee032862d04320c2c189863324c600a407f862f155e09fc3e186ed24de15942f9861d0b56150c09f827a84ff0c4c3198aaf24c603fc2fa861b029609ee6da8bc4843350c409c81830c662a8422884550c6601940c1944d20fe04e40148ae104320c5c330866b1106085c1378963247229fc5be834f14b209ec5384239847204e210cc00b08aa18d4317862d20fe04e42ec8b9510d617d43e186ed23ee0c5c29a8f6f042e08640c58b6b0e7101960328023002a07ec0ff8273027218cc9f182be84e703fc2558bac81c703747808eff0eba3be206ec0dd1ec61d847ad40dd8ec61d7c7ac406584fe16a42d585af0baa17642e68065286218cc14a80dd03060afc09c802908aa1144139861b2ae2038c2f992eb028a4edc5be898514ca1cdc5e84273829215a459b86b7062e1b8c12484eb04ed03760c182bf289a41fc01487c3226617d43c8861b0e62052426692f3247101960c180dd00c9060ea26813913621f2422a8b3281bb04e459383132ae1019613f85cd289a04e401480650f8644cc3c88731005a037c1388263104d0196014827f0baa1fd431981390306220c52985cd095e1764a2681bf00ca18cc83f8139019a27c4139845501ba163a032c13914a600a4189830b13e24d2c1128aaf00a22df44a78064830704e4529827f0bb21754319944d0052263411c8b7d0626060a13fc633289a41fc09c8029259a186430e80cd13e217d422a87c3136247dc52882bf04e60c4c2b28223130a1cc406f4273a59a04e44d88633057e294c0668455037e27c483f8029062e09c411c898d11060374ae4864b1412340a11cc1ad16fa0f64ae3868d129d037696682bf1faa00a444190632b92564c68481ad16fa253a014c5d70e921f8c01480dd047204e467586e5062e1f1c1518b3d0a5a2a8211cc7e32b061d243f185d700520374154831b04fe14bc1438b3d0c9612543c0869f26f2477436f86e30c9208e41c582a304e614e456e82b102fa3a3c89c8f67056a319c4ec89d507563b4a15ac2b505920d446478d171c560b0c70f42c99a6632e475a8ebb058704c42448a16856b0d241ae8c8d1c3234547098d77024a121c50b42b1869a3752154c7e32bde1f12143c7e301ba0c6c3a485d70c3a47ec2b4427f8e921e443c986c50f0109ce13a878084731f8c2eb923681bb1f8c2eb92370fc60374ac1421d8fbe2a9a06ec7e30e92175c0a485670aca32142fa852f0f8a261418187810cfe0cec5d482be805307fc0fd87e30bae037430e9237005103762eb87e303fe07ec00a8023246e03720bfc9d7080e102c09c89d882b3102457b4141828205fc63d817f137e05040ac85d707b6101c99c89ef083a08744f283cb1d95087611c8ecb073e068c0d38de7199e1dcc13a8f9882ff26fc0a0815907b608743fd817f13850876674814082b333a40ac847907b627549e0817f880e0ed47654159973631ec4e6840713c60f2c20e8eca828311e41ed89bf13c21e3420381e50fba272c0ac817f0282278a0bfc9e10fba11e44df817f15ba50844ef9197032b173430392a50e1a1dcc164417f8eaa06643ee83cf126e236c4e686910f42277c30384f727c256f441680570a7d05664df89e1079e101c72989d4828310743f58f10819b0094248408b902e03d203ac063005501363b585fe807f022c015400b8ae200fc0df800b00ea0134137814506ae3eea026c1b300ea15c42bb84a5009a00fc0d98571027901d6026803f0ae201d40669417027b2df451b40cd80ea15c40058fd7009a0334137814b282a02b203ac0750ae2002c7eb804d0bf217c406685b10b6616a4028813d04de052c0a080ad2b2a0c6c2b485490bfe1b9c88640d184c60ba418d40758ae2002c7eb804d019a03442b4814b00ea04f6028819480eb09c42b8800b1fae013435385a90be2033406885690c321ddc0a585b10b6616d45ec8ba90cfa07ec16182b50556086c03a40d18bf615c40058fd7007e013433082711ff21a9c2978ba90bf2)) (q (ReplayFast.packedGroup 6 0x92c18789ab08023cacaba8fef1cd23b4c02e8673265620047f68ffb26663c2c1c283eb1d7d11e61cc813b1a9e050c78e82ab2806147c78b897504e255d2229c975089d0e6609d8d4f02863c741cc844f8a3e3c5a215c36706290e6609d82bf02860e5e3668fd486fb134c26b84b31e2d0d9e0128f2f00ca02041b387d113c50d9e0328081027255c403281391e5e353c1b3813119aa2d04b1543679a9e0d9c0988cd486cf0afc6a7836705c2049c6d3436780ca02047978139062e09d4b158f250bae12fc23d42c397761cd4796410d881a1c7c790409981322f7c4ed810d058627543a6834b1836277a161c02913c61f4415289cb01322f7c3c3901d058624b499692b4869744e481e8b9700ee057c345900a821b02644ed802913c61f4415289cb0f0e10a4389879f122e248481888cb1f46407c8ab909313a2275439e89df032244e481e8607222250f40b695a5268e4bb47e09160813300a44f187d1054a272c3c38429126e134c1a5957f021a1c4c3cf8917206245fc7d187b1203e27744e886cf13aa046c04c82b086971f4456e840d2096496c4ea89dd227240f43a684c703510436aa1802913c61f443c389372afe57cc015810d13ba0bfe8bf8e0a821b4f6c434810d06350b0e3c385d90fa224dc80e904b125224b40708f8b202a23ec888957f0ff21e7c4ef87132be60b0caa1802b27ba27740898868858757cc4ed924302be2afc8ed42a593c60b0c4e885511252405415287510386275a161c9e30fa256cc4eb878f05864f4480f89e1047a2752161d5b32a92275a152c9e322ca0a948b280e7227610544f187870fb24cb44e89211125a23ec96c86ff0e062774345854b17be38a462089cd13c61f642fb916501ce0a9499689d12422058c49489d5202a3f2c3a889d6854b0b04ad990cb02fe496a14cc2a513960dbc01487df13c60a64214833309a6557c08d93ed098e17cc2a086cf0dfe433c90842a583ce2a141528a9b005254ac3f0855d0e0e0ad647b88f9202a235c8db851b01c21c4c38b9407152d0a960f387d90aba1c1c47a88f7206240542a88a890aba0a7c595939324522a3c546840d05371da407042998bb2272c4f1842917be1c1c59588f513ae40c48dd91572422275439e957d08b24cb20bdc17b23550566804858102b10a5e3e88f2e84ff0facabc8296833b01441be40df8052037ca3d813d9e5e09fc75840df857e09c418e85d7062a19841128a071376037c5e4912f027a004c007800b2be62cbc0ce9247175104f630892a105d6053206fc27114be0df433080df088a289c912866104e2089400880df175218dc14d8a5f06fa1114513867b298e41e42eb813c84ff0a946b8413d862a0c74330827f001626ec1cb82b505fe4ba40a1810716fa114424082c281bf09c452f87fd0cc208944ba89bb0bb6037c09e895d1165037e01290750efa1d1c06f413dabe604f20c1c183194e0a648778c8e853309744d940dd99f23d347ad8d711d0603740c0425f84be3d6a03ac043017601d214ac1450639088e3a68fc6843f00e45c2420586960d8c6f78ec2840700cc6b241d7861e054e1828a9e823715942b089da822f2cbc5af861680970194040804b022e04e4ab88633057e00949668153027203344d0811b05be267c74782988237238c9ef8398822f04e4ab88633022d012e02585d7004a4b340a98139140e114a08bc025027213bc24d404b804a4b340df804b00ca2b945738da3082a0332025c13908220094966815300ca020409c8353009608145908a4d0452088c5038a5304c6003c0088013060e06fc10f8739019a320c4df91bd18ce045c0eb9597023641bc227921b06ce258c1014205804a4b3439a8633009604e415f8205060e0d544c580cc840b04e4025806501020a5455782052b923462025c42b0272054c500802506aa238c02595fa88570094a43421f843e054c09c822317161cd4385842a843f01940a98139044608a40088a4d0102281c18389ad15723e849d3849082a7009409c84791586087c0288b6b02a6265cb05817c843f019424384790cd6199c3308139149a2b0c3168081037e55c410f4491827255c40df84950e36124224ac1bf0e2e2b9210fc495043e2f04adc8a0e843f087c4fd449589221c6c44182151f411246ae484111a11121e23c866b299111e63198025090e11e40328081027255c415f848f0d360c5c16f80cc891f0194b15448780ca020409c9571093511e6316813908f2126c887847b857e019409c82150dea1a6223cc06512dd0d061a283410516086c01544558e2210ca228cb5d1e39113655383bb15d5111631886390d4910ee5858aeb08762a4220dc7bd0ddd102e7698deb1d7e39a466a923d00620174aeb439f8272102c1cf441380da52321bbc3770ba61122204c1a7137d0ffe69f851f1dd5060632881808307329c12d818287b335d40928d0c87a71eec85f400d801a2a4a1e4c2c508610f1e62885fe875b00d426b83ab80ba211cae643a59c7e1bdc724439f873e01963f38064873f02041cf87e9027255c497086332b8a2c021cfcb0115fe1f5404089d7027218ccab8802524590e2ead88a9086ef05cc5c0436d8c2a2c241e48a3086cb00c401a8d0a86bf00bc041434f97322c241d88aea869b1aa40068b110d262aba1a4d15f0c2e186c47885d70f9a4ac2199c7870de1) (q (ReplayFast.packedGroup 6 0xbc49944031800a006c15f8c49004e39a4018824b061e09d466a8ed3006e3cac445867707da3e6c8b780290d4100de12a8da7000a53fc6a740319892009c734801b1c6652dc01b8cd502963c7462480271cd2001400d82bf04aa369c6a780b3024608c40188f2a806f09546d38c49004e39a400d8e33000a353c12780371e564cc4427880900a3090499340378036001415f8031911600a47fb402f80be0b4ca21401b989201cc00d866104ce037c734401b80e600146a7820319aa00bc12a8da700b600dc6f580510156048c792801b01be39a4131822500620df404240318166200c40880d4803701cc018801b000a353c3368f170a3e159478e407380e600146a7820319aa00bc12a8da700b600dc6f58051015602cc09182c1060a0c2407b822512ea206c3308f17100a3c9426b808480e7080c66a80371bd6014405580051a9e09546d3852700363cac018830506120894110898d12ea193433083711e5a3b4c78b8f251d7e069c249866f03f21c2499386d111a900c6795820319aa00146a782551b4e048c0188e6901be0b4c33686611e2e10c479240319e5602ac12a8da704c63f2474f82cd153d006e01b8deb00a2312413f83030dde261406f8e6904c63f2401893350d061b84aca8227003601c4039914306e20c843de877b09ee17640bd40df84520c3c06f4229800a353c1018cd5005e09546d3805b006e37ac02880ab024608944c6822904e23cb41a383711da624fc7928ebf030219c432783850e123c5c11a83ab1092134c46c87211fad09fe1018cd5006e37ac02880051a9e09546d38123060a0c2417182e912ea089474f8e691e2e19841e48f24840702ac12a8da7000a353c059812302963c741018e6904623cac185827f0a4e0cac74f8399060a0bb44dd8f0b07423c921ccc2031cd209bc06f432b8afa0b8c3168f9a8617048c12a8da7000a353c05980ab02963c741018e6904623cac13782c1058a0b3c74f8f0b055626bc07c844b062909fe12a8da7040639a402f80ab000a353c059812301ee206c40c88e71fbe08cc31286711e4a19844dd857d05063a7a118c05f05a6515a101c14b04de3f24018822e806f00dc1318fc90062080c0a5822f9c8a55d2101c03704c602ac66a815f034206b45124037815609546d380051a9e02cc0918e6900be080c78e814b19aa06841b3932710023fb440b93311e5600dc160830905da08bc07a94e7154d00de12a8da704063c740a58cd5000a353c05581a1264e200c4088e1110023fb40af8e6900be07d401b80b30246037c13891c11da6102c7928a29128e44fc3cb82c50fda0e047858e9f029e09fa101ce69000a09542a5814d000a353c13780df08a60c1206fc367015609546d38315153e0aaca5940ab84aa369c0028d4f0166048c06f8cd502963c741018e9f046202ac6f5803701aa203c7e88817107e3cac7228e6900be0b142a780f68157037c66a814b1e3a092c0028d4f061602ac227430b81be33540a58f1d1e4a1bdc7958e4500d108c606f8cd50296092c4dd8f2506ce0c54aba82e900d1080e06f8cd505563f244dd80ff80d23c9206fc0df1d3e3f2405f40dfaa1a3c941258279006202fea7b8e68806319840fd800518922e745d3830506160b94112805101be1ddc2004005828a080c94e8a1d028a33540a48f1d04aa369c02d8203017e4a7479282b701fe001401880351bd63c5c4c683710cda3b4c7968ebf09f609043b0832b1cd103fe0a48f1d028a3354101929d1e4a136415b836704aa369c02d8123010a20047f680ff062a0b0444e957505d239a207fc12304aa369c0a28cd500b6052478e8203253a3c9426c808510023fb41318ed31cd20eac3388797070a3ec47858ebf1d3e0fac47040bfa53a3c9426c82b7017e29345a98f2d01fe3c5c1258263127e00d4769932b1cd2202c33895ce840709546d3814519aa016c0a48f1d1c6600cc76982592656200c41e8a5b1e5a080c1cc834725fe0d8c118870d1bd6430c7b5439984063b4c0a28cd51c6600cc0a48f1d04aa369c02d82592656200c41e88011fda54e41078f250c3e09ac73493311f623caca208e9e8463051466a8ed3034e0d9c1188ed31c664bfc1b190371bd5080e23c8e33028a3354769803302923c7412a8da700b609649958803107a296c796836702460c541cc895701ae080c1068b6f1e4a3c5c1a384950eee495c1e244799da6051466a8e330066052478e82551b4e016c12c932b1002205c09182c108f23a7c05b80f701ea14a40e78f2b05da3c2a23cced3028a3354719803302923c7412a8da700b6096499588011fda510416e8f2b266239a21ccc367062a38cc12a8da7028a335402d81491e3a048c1cc958324c63c5c35384d51e4a0974a8e44019e5e1c94a3d42fb820a040c95d87e30ddd09560a18f1d0802095479792632b061a9c17d43999e5e3c74248865f05f71bec7924255880211e4719839905c2050c78e813f19aa048c12a80251e4a0c5412e820300ba39a417d957484ab100423c8e33073204fc66a813b1a9e00bc0a18f1d0246287c734805d049e121c09c849509a631dc40088031fda20f41048f690c3e195c9998f2d07021ddc12a8ed2892b1a9c3bb8ed31e5a4cac9b18a5a8923244c93184ae890f0b844be83152b52525a200c4791c660e6409f8cd50276353c01781431e3a) (ReplayFast.packedGroup 6 0x6c00282c105ce0b8473482bf265202ec424883d00820144027899a80130d9c00d8063000e00247928275028e09cc194400980361b3c1b3800529723cbc004831905c20afc05d8b46801338cc329801b1da601cc1b38063000e0014105883b10823fb44338825007a0c6c1348e6911fe3fec74f8f0b018a0ab464981d51a9e017c01c80091bd5017e06280631892011408c814f02ae3afc1c2832707b6184414e400982be068c0b38add029e00241bc8bcd0702239201ec2e705c239a447f8e9e800f006c7198ed3000e096c12680319e4a3fbc73440078036017c66a8ed300e6018c7198005010a37ac536803d000e55cc018953d041e3cb432c8f1709f24c2402491950b06046403ac18b036100c602f8cd5003638cc6f5803d00e63c740028841104a517c01880751a9e04d413a89cc806337ac0a78166800f38cc0428deb007a017c66a86cf2aea0d9c002800704ea20ec18e8030810b006c02f8cd500c638cc0028045010a3c94056883b06ce09d4054831d09f22cb2056c0851e4a017c66a801b1da638cc7f68007286a39a47fd8f0b05ee0d9c19440079fa23fb400d80051d3e0d9c7f782751cd20c7400340858dee3c72039c0631c660d1c97f836306a637ac0228157023201d415f40319da638cc106914f04123c5c79289a106c613e4018405f9e3a006c71980770066017cab98fef1cd23b4ca57931d0cb2195c78b8f2d00e608241a392ff06c640a46f5407380ba38cc019951b1085017e78e801b0d9e0014ab9805f018a0b842d194e500e6353c0998ed300ee0014616840880e73c74ab9805f00360b840028fef1cd20174719824f00664b1c78b865909aa3b4c0d380871002200c7f6883d1ff6083c785834713164bfa02fce3300363fbc734824f00663a7c12082c72652213c404805d010e157c04140519e2e3b4c32c820f06c62b146f540419802083479292731e2d006e00d8da71c6600140288cd50086017c1568e9f107e215c7dc88e7010a3c740398e69283a512c79284f51da6194c78b825b00823da2042c05119aa006c02f82ad1d3e369c41f86f71e4a09d442b88e71f72010c719800518921be479780850cfa4d4ca2591290322140427c91191e2e11044d08c02810b369c7348073a96e4cc202fc01b000a55c2028c01b1b4e38cc0029571055a3a7c05b82cd107e215c42d8fb9103a30047928051041a3c5c9398f1d0a5250e201bc00515c1006e6d38e331a9e0afc00d807300be33541b38125000a00dc9ca8e6905a6274201bc05b024a02cc16082df05ba3c2c01b8e6880bf01cc15f8e33000a13fc13a9343015a2974a48844506ce39a40cf875b136e0c6c02f82d30ce60a2416f8b8f1e160d1475f8389046e213443e8ed325fe09341eb40739c663c94a8380731e2e3c9471986531a9e00e415f8005010a3354092805b09ae540435d951d10020d1c7f6804b266239a416e8318810b0afc042826905ba0d9c055c005063502160398f17092638cc79286531a9e00e405982bf03e61b3c0028e6900be4cc471b8849068e20f43f7914f029e012c76989a106c64bfc6f5930f1f820114a77808506320a4418887ea810b3c94a5c8f2e80e738cc79286531a9e00e405980051da6096c0398cd5024a016c49c80df1bd6039404284d3015642a479640e59c663b4c12d8d4f007207cc40088030fda20f40a79539068e409c4d040df84b600e41b181a516ee54e2055cf251da6096c52d8b8d108501ce7698e33000a012427a944b1cd238dc1b189a1006342a46f5401b8d9e006caba4021977e27da00dc01b19aa369c6a78f1d025202cc9a180ab1cd1006e6d38f1d1a9e04a405986f71e4a006c6a7844f1e39006e78e865f00a2369c62482311cd209ac16e8b9c800b008466a82551b4e00c479280051a9e006c71980b30246506c06f802119aa01cc21540df84aa00140108cd501be00c47928d4f003638cc01c82bf1b4e048c07b8e691da6069c9938803100e20f441b953925fe039478581cf090207ba07bc0210062006c115827681c7016c16781cf2bb62272010c0df000a006c15f82551b4e353c059812302963c74071830904d20c4c187809d012639a42d18ed304623cac1f689b101f200845ad80f70a8626140eb8f0b0f7a0fac79789132b06122c0bd82c283af0b3c0e78481167503de7698e690b5616e42db95fd1e5e1ef478583a7039e0e1c2408b4881c7052c78e80df00623c94002801b057e09546d38d4f0166048c07b8e6904623cac0eb80e30429075e002801b057e048c12a8da71a9e02cc06f814b1e3a03dc73482311e560b8c0188f251c6607e437780e381c6001400d82bf05c6037c12a8da7004a1ef418a8f0b059e075a0fcc6390c5a194c0ff80b30246192c07c821e81ef052c018822e81bf00c4792801b2a0e38ca018c01b1c6603dc66a803100a30964769403181be00c40288e6904d60954002801b057e2d143268d4f1c66369c0598123043d014607b8cd501be00c432e8f2d003638cc028883d14b63b4a028c2551b4e00146a7801b1c6603dc66a824f1006014207bc0df02963c74018865f1e2e001428f8d4e81bf00146a7801b1c660afc12a8da70166048c17182dd1e5639a40398cd502963c74055d4b7046101ce12a8da7000a006c15f82dd1cd2017c16f8f0b05c63cac1608e331a9e02cc0918037849e))))) (q (q (q (ReplayFast.packedGroup 6 0x140308aa680bf1f7426d405d800a2a942038aa680a30014ac0404b8c921dea023c005179d010e00288f0807f00142068b02804b052c366400b87da0c3a002c00500ca0202002c025000a18cc09c95710936019400592cd037e0c5cb1585d72b5212fc23d910f0d3e290c3e88d5327063572005c005027255c428a80cc800b18cc01f8139000a03342238316800b2b8401292cd1faa0194131826f04e20c1c12581390c66002c0218279000a012c02386f50ec63bf2025cd671eae07c4677404383d604f45068763008d002e319806504e20c1c0128139001603e4021400b84e203340328025259a0c1c3198fd504de002c02e804b04f2216433f962b0009012e066802503f60c1c005804b00ca565c02e86190bee18cc10b8271027204f424793a7054619fc0e083730b7610f4028405d8c66009409c85d70c1e0fbc247813c80a3076423b404d9ae236f40928cf8808f1bd467a8f491ada060473f4043827a114437d8a0c80831b14026403f873e0d9a01ec4851dcd00ee0e1845f07f900de0f489da806b07a45194033a50a07f45d5850c80632edc58483d1146100861b492268037194c1289034801319c47dc88e719fa453a002c009000a3f2475840059e02001412f8cf8800b04e40028cf91e9a3d6c74180dd006a135c02e8a032b2a021c1b98df5100248f476440098272092c13882630c663c040028d7119f23d347ad8e8301ba00d426b805d131a021c6fa80d3100248f41d68ec907022592002c13919f203740d2898d1be9000e4bb803e8003006c0018001000a0d9c004802913b227344f187d1004208b490840218852109c21189cb2b562742004c009000a0d9c00189d880130024002836700060004795802114321f844f0402f804a1faa010d4cd1e5d006e01b8139000600144ec80011e56001401b813904960c6c17680099e16120476940078072453a001c3670006001c66a4003800604c46a74007800e369c00180011e56002417c845704de0afa004c0031a9e04d478e40078006049c6a7400380023caca208e9f000639a40fa8005000e0c7412580091b4e04bc09582c51e3a33544db804304de0c647928ed31c660bb433886531e163ec40e78481070e2124426888f087e110c1ed827d1d120f943d48201105a263c5a788d10e86006c3e68703219e1eb200dcf2f044618aa004c00700023cac5928f1d026e2a7466a4007800639a40038cd50012157478e4009856e38cc0008f2b28823a7c00280091b4e006c0108357250e3c5ca5b93fa804313fc27a8f2527fe3c5a00dce33049623745f58ed3107626841b1820d1bd63c5c27a90a88013018c1778539251d001e0008f2b000a04dc0958f1d1b4e0bbc29c929a8007000479580051c8a33541b3800301a2001c0958da6800f1a0c9b891cb057d000e0008f2b1c8a53f466a40018002001401980031e3a001c1388f708003000c78e80091a9e04d4003801b19aa0004002826f1399006e0108e69000e0aac00d8e9e804300847f780032ae500860048d4f00063c7400080070d9e00146d380b30a5204a40178e690042335402d933d008100860fd804704ca0082004c2b7000d000e003800500120aac0018cd504de00ca001c367000e00247e48e6900ba0aac0008005063a09c47698f25034e00c416082e105be234c6d38f0b109e04ac07188090006020a018c03d055500260048e9e8037000400382b707e202d46a74009801233540008007000a006c13882631da6400c73481a700ba0b1c119884f101200c409581311b4e353c05d8fba806300141af89d11a9e2944180401b86ce00040038005063a0adc6a7813113990026000800703f60014023826f06ce006c18e8d4f006200246d34031954e27340f38a8506360bac4164009816a001c41f812710b6205406a803b26363c5a000c24b000a00c41b3831d0012369c00382ab1d3e20fc42d88150036353c059812700a2000406a4051849600c41b380050012369c003801b1a9e049c18e82ab1d3e0b3441f885b103a02cc07a81cb11e2276414c80990d222782018c007006e00c4020c2ab1d3d00c6003824b0012369c018803719aa353c41f885b102a384201bc24b000a00ce1b3831c8063001415b8037063900260048cd500623fbc05f4031943a002612580070012006e1b38295056d00261258007000a312400d8d4f000e002412580051e3a011c03180a900d23c9427c844e8013092c00380051892002400dc2e7174608ec9a44009800e092c0028063008e02a427f80fe800f38cc00d80070012092c0188cd500c600cc15f836705c202aa019c24b028e541c792403184ba093c0184009803600cc020805100110106339866f006100260208d4f000e006c719805f1e4a3fbc7348ed30012212441e9323041a26841b18f1719c237aa004ced30036010415f80c51a9e00cc0048cd51c6600149998ffb07020e147858ebf11ca055c09881a7035a26fa02fc05f001233540208d4f00660014098932d0052278202fc00919aa38cc60088431012006c02082bf018a001c002805f1cd25704179868f00e5017e6a781310d1e31da020c03300123354003801b1c6600140288041055a20ec74f88ff1cd23fbc5e384131e4a017c039ced319aa158461681a71465017e00284d7258e3c5a028c367007b001418c40339c66002466a8033000e) (ReplayFast.packedGroup 6 0x61ca6d8905121a21bc47d838f083e27441ba929713b902ae7e589a7007e021c00680250b8e1f7486386cf0d1e308c47c88d703d21db45164087800a00a45848005121e418436791910f9a2764863800d1462157c347870511f23f2c46b90f115d500fe01f84630daa3054ac581c30f2a179c4a0912f1f962d6c83e928b134e4a1495b819705f626141a0830f027e01760c1803c807f00340028af70bce2bec0148aff0fba171c347803f2b7a2ba43b6890d11f64a5a01fc5e715f600a43c28afe804b00a4012805d162e021c01f8afe810f1f7c1ba8ad50832548429b806380c630740394063800a0dd456a8419080e0f6c3ef89e1130e14dc0c691f501b601cc000834f201a338c1bb8add0722084c979405d804a00fc57f87df13c2101c006855523b2036c5958ad50c76011e180803c807f431ca9040258bce2c5c012956f15fd009600685e7162e12ec01f8af3004a578456a85530a221d4436d87ff0a5500fe20385e7162e00340cc95bb08d246b4aa795bd15aa077c2fe855308320f4c3098036804b28e420b83b5004a1f3403940379e0e11ac3de8ad50db63c7a012c00d0bce2c5c92692cd15aa557458d400d801a276c0128087162607a40f38a33152600a48638b110fc22be401b8375159e14dc20c8aed006b0edc039400d804a2c4c00680291621003600280870fc200340e580870bce00da012c035010e011c0128aed272624a480a805d146600fc914405d817e011a012c047004a02fc5194025808e009401a4047800a00d42eb8087015a011c3d48b0f00c628cc02e9021207a1d340c891d31f962b3c436815f008a2a4c7d186d9118e24b4070886312ee0cbc41c93bd038e08ac16b93d904f2276c9be84c50bf6045a02ec005010e018c51980ad0f522bb402e8acf015600f40b183b301ce4244a628a928157021c02e8acf0db202b45768c2b272624b447d830f2a66276a02ec087015a2bb461580631466011cad98a9303ce0172031c087161e1e1c0568047284203840558a931f962bb40318acf247e44bc8968b0d13b6039c51f4063a72624ac43989291f16020418f83b50b8a119c5c3840f12be00f201ac0050f52021c3f58b1100c24b345498037161e179c031803513b502b63ec8086808f021c57c8407083a02b40598a33018a00140438b0f15f2101c4bc87a9008e2bb44cc8893203655fc01e87132be6043c4ac80cc808f177c043841d080e25e481e874d23a6057c02288c701c255fc066812303ce2a4c3bc8b0d0aae011a066c087083a101c4bc89db0ea2496c48b8b0d2062046c08088c10d9e445a062c005010e2be4203841d015a02cc519914b15ba03140128aec818b021c20389791726220480d9183152606e43898acf22ca1dbca6c40258bbe021c8e984d11526079c01289da815b001404387a90fd62c449f780ac817f1b3404381e90236412458640b3810e101c0f481e513b62a4c2f3925b161902b69668b0e807f0014888803f15b902ae0f28087800a2c0a040d393076a061c4254073880e22543a8404793b61d340cc80290bae2c4c3c38047047a00d2023cb6516262c3456786ef084e315c625905e802f0cbc4a4819d002d00de3ee8b0d008e2a4c58785c30e2e00dc51985d9031a018c8638af9248a247446b94bb15da14dcaa793e1235a01a6ade80658bfa0f4a031c18d0bb21d6c589802f118a105451e4037961e0f3c01b8b130dae253201bc3cf12f21f7401b8aed08d23f2c57c84070f1a49143d08921119651d40af81e913b61fdc07d8c82806f0f3c38b85c30fba1d040c394bb0726241457c886f182a0c7c1c7841f159e44bc01b4047808e181c3ad8a331526063486b943d005e0ea48638aed15f2166c85680e0808f181c2b887dd0eb62c3454992cd005e03c40238af9123e101c2a788fb23da00040f48acf2a76017618289da808f181c2b880f113722be201ec005154e00f40148aaf00c6018493d8a84807b01cc0348005154e00f402e89570bce159454281e5144a01843668aaf155a158c5548001093e15648f38f12807b0194040806500d200f45588aa9000a2a9c2ac8047010b103c041d53b0001011e0028aa70fa6011c38186d902a500f6002806515622a9c551939312524054041895700c601a40398aaf0aca079451294c10ac62ab4af48aa9093e48a42ac803c8107019454280690bce01ca032c02900ca2aba040c005043a255c03480730bce2a140408a250e1e158c5574081800a2a9c03480730bce07945424073800a2aac5588787043a0bfa034c00500d22a9c4e68ab1043a157414f899d008e2aac38180730db22a7c08a808080e7001403489cd15620874553808300e60a7c0234083800a01a455389cd15620874554855f053e011c38187070db21fdc54f8aaf03ce2a1411e81e9144902060f38a84808f001455388f511ee40c480a85510ea248a454f8aa5008e0a6a039c9cd1f0a1b3c9cd4069800a2a9c5588aa3084627340f48a25272624c444d806912524054242922880d30014553821d139a123402e81e7150a56cc18d4063800a2a8c553875b076e018c3f58ab1084649e49668aac80c700145518aa7076e08740318a8500ca2a9402e84171db23b2c3de846b1daa2a7c36d8aab0bce0c6a032c00500c62a1455390c7144a2f4c002846303862a9c2f3912f15560774ab48a9e80c7)) (q (ReplayFast.packedGroup 6 0x24dc303802513ae05fc3ef8037137e0634101943d000a0ea482b800b13aa281401a40258386173430389370ae215b4000840d01c2017c3ca802508c6463407880571e1e21d40f0405f8c0e278c02f904927da277202fcbdf0386173430389e30fa215b482489dd0002103c20680e100be27549c9892d11f648fc996870280bf017c3b4845b217606dc8298799025e042c3978120815f00dc4eb85710c0e14f4040c02900e70dbc4e54037806e0f3c0058029006e0f3c00583c101c21cb40cf93b5093a010c4f1841d006e0f3c00583b513aa1d341e080e10e5a0f2c01e904f001a172434a888d0f9a1a2c5cd8199265a2ecc46084b91256069c2704037806e085c07080810fb201be01489e2806f05dc00583db126e067c2b886070b9a1f840f289cb004a065402b80730e261cbc393821d13aa1d540cc8469006e1ae442880af0b7a144c3118f7b0056030c037421d8b96105c594407382ee002c3f081e5139600949da84a900024c2c36186b12326275420b8072832b002c4eb80e1032a166c8cb89d482ef00bc966408183ca272c396802913c6107423389d102ee275404088b511260c7c4de803c842f07944e584030782067c01481f913c64c4423389d513a211940a042158baa0032107c0290015083602b800c84133bbc1268e7281330ffc7784005800a0262101c005054900c6002803083f30014a3d41f5800a0e2a0f9c00506d907c6002843a83df00141a741eb800a11320eec0050691043e002810e83b7001416441d7800a0ca20e4c00507a906fe0028b50837700144ae41b1800a21b20d1c005220d06760028a40832f00145ea418b800a4d320c0c005277d05ee00293c082e700145dc4167800a4d720acc00502b1058e0028ba082af00146204153800a4e220a7c0051fc1051e0029160827b00149be4139800a25c209bc005063904d60028314825f001418d4119800a2c1208bc00516ad04060028a7881ff001457b40fb800a2baa07cc00513b103de0028a3081e7001458540e5800a11ca071c00508dd037e0028acc81bb001454840db800a2d62069c00508e903460028470819b0cdc5cf40bf8e7e1c5c3c389952309027e04f800c814700a43ed800a80cb001456e40638c923e6201bc7550332447a00fc0a30019002e0028037162e007c06680bf01a21f7c005952b0a6e431c9df806315fd002e0328037162e02fc06687df0bce1594a60915f1636002c0068559093e0c3c00286a7069a4fd47a7400ba98215942ec800b119102fe01b8b17019a28e405f952081a3001401b8b17003e033456a8b1f0db218ac3f5855115c64f2c4968bdf256900de00f80cd15aa554400f8ad50db62a64068854f01a6033400f852701b6039c9f280370dde00fe78f84851de500de20a80cd007e118c9318aff080e00da06dc01f019a497456a40d181a2034e00f80cd15aa57544f040d1800a033454c801f15aa159c00680250c562c7c8e29295074503360028b08818b03cc93440878f0e06248f2874507f1002e2ea84c7012a141402a804f095a44c48b785f323aa3fdc985800a80bf070c22d832f07f5007e0028b09003e017c04380c5153217dc2358f7480bf017ca9040c5803e021c54c8b2f0049021e5aa805f803e017c58b86e7253e007c1ba952a80bf1f7c00f805f15fe261c043818d004a11ac82b913b12a206e4203817324b215ac58d40bf8bce568200fc00516125214017801f1532079c4f0805f15fe06ec2038c4f24b2079458b93cb1471007e02f8aff080e2c7c20e94851e22119400f8929202a017c57f8407290a4982059d1d5001902b6230828925421f34aaa939080bf0014584805f010f0194182952a80cb0014154808280bf44bcad99520807f00140068029004a2c2402f8acd007e06bc582403f8bce0014012800d13b2157c0328a3100522c243ed868f097a1c1c58388f90b9a235ca6d8aeb007e553a032c005004a017c566802916121f6c0068971031a02cc57581af160a179c8fa89d904c212f401e8b0706ee338a02fc005004a25c42358701000a00941ba8b0508d600a458487db001a28c402f89d92b76040c57581df03ba0f9c2dd91b080bf0dd40918569000a00940148b090fb600345188375160a0724455890d29b62bac0cc8553024653e411c403f833211a40564025804a1f84012803f010e017c059959d001a1564595405f810e017c5168469007e0094006868f00ca26fc2af8b2a80cb06642f395bb03be28d45f980e70976154c7bc405f807e1e342038087004a00341e780652b3a1e8457885cd0c0e1b342a5805e80cb00941e7806508d200fc203800d017e031434781e90aa622644e840bf804a0f3c0328469033200fc01480bf018b07a40a040bf879e1e34203800d0d1e07a43d089d113ba277c20c94290b9a181c9038f0880cb11a40cc803f0f1a101c0128029001a179cadd954f2b7a4aec03285cd0c261a3c05f87a1162902fe34785531e3502ce23481990bb228f4056c0652b79021e006803f004a1d041db954720f501960ef806503b501a61e792d4807f00140438af7010e00fc4eb80ad033211a405981e9145e176449e913b00d252f2059c53703d228ba056c08700522bfc01f89d7001a2ba4055c741076e1f742e3855f0d1e50aa043c03f001a305418f90c7010e00943ee8fcb213202ac4ea89bf0e82) (q (ReplayFast.packedGroup 6 0x1a4c03b815f02ea2d0c57e40d1951e00f457483b3167210840148b0101a21f648488ecb081e0a7c56540e3831a44ec0ec810301c5077e235810303bd0aae0128270855300942a342a5801a503c13742a3804a150a091c23b0055029e09180a68153048c054414d8246463a052c123014904be091812e800b05340024095812a0012050c0a10009027e04f8004853f0c14002429d8aca00120a1c143000905260a48004827704ec002414b829600120a2c1450009024e0498004820f041c00241038206001214dc30f00090a661848004820b041400240d781ae001206cc0d90009022604480048123024400240fd81fa001209fc13f000905fe35a817e852b10d465e404194ee0102102c35d04090a1e14380828013094400442938fa20cca148c6d50c8102a626980a884ff134c257427d89a612d2139c4d30d4d0036285800c84e3140c006426f8a0a0032133c4f30019099627a800c812b0254006426389ce0032050c0a10019026e04d800c84c312a4006425f89f2003212ac4ff0019094e278800c811b023400642418b9e003211dc4cb001908e6264800c846f00041b483511bb108d61a9843284670dfcadb82128463215c7dc8c02845f07e419942198432240c12e95be845b0cd4262422ba3920032114ca730dde3c3202bc69100ad089e0068b2f000908962d894aa84471a7c0064221801a159c00240bf8f9e02fa04ec09d0009015e02b803c8267153c54a412d916224748ce4129825a31a40948c78825b04b40998cfe843f36a46aa812519b508761d282511ce9085e10b8dff04a6388210bc259049e3962107c6930079080e2a5839683ef034c19780e483c33ebc81887b10f5e1b3c2d2859f03a245744674017a84a005c5e441cf8fc2083a0dbc561001906d65468a8f05aa2a6a00bc0170526256a0d3c5dd0019033621985e301990696324876b08a90656471806482ff1ac431f8ffd02b105063a6802e826f1a3c005413580021f343ce8bc5034e3bfa04bc5e30279000e04b80028257199c52b41218d22002a07cccd11b4a04b40928d4a81eb142400640af8cb60b6a047c18d00e50206a2a800080e7459c4a9406f982200f2034c36b1111016e040813712ea016c0a481450d7e141c006806900de13547a3406f810204dc02d81490d7e3d3a034c081026e016c0a286bf19dd016e02d8c6d281a359a02dc05b1a5e3f240348d2480b7023c40d8081026e25d40398d011a9a09e44f5940d18da016c05b8123026a0b0401e80f5039e355c172806f1a49023e040813712ea01cc6808d4d04f227aca068c6d00b62b641b28d0f13260d1c05b81f71ab6124c41187f302a234d41b98d69124e15ec0d2816881030adc15c8d6680e7050c09f8d610a0e31b40da800c80df094c69e40699a7a094c01e405f9b3204ac65f4043a85a003201bc08f00190096263800c800b03e400289d7006e278c3e8802513aa43e44949015008648a2012c05f004a002c01b8203137e010c00289d713c61e3c20e87d100d22e6c53589d080d300f41e58ecb08ca04ba012c02513be00dc10189bf008630944f14043800a101c4eb4037800a275c203802900161f8400289d7006e275402189bf079e02bc0f289df139611a40a0924525962742021c03713aa00a400587e1000a275c1b789cb004a14dc9f084652276277c16090cb037258a201bc029001600144eb8741076e0dbc1c989cb004a277a002c0050fb21f840214005806e00144ea87410e8a010e037800a800b001401b8069032a278c39f800b043a010a034c00500e600dc39f8216800b00dc4e8808113c61cfc0058005006e02044f1874513aa01a423389bf02fe0f040704081806e00a4005874113aa3f2ca40403780d204840f0803713a235444f18029001624d44ef8025010100de01b8073832a278a01bc03713aa11640f08069036e002c039821d80d20094ad9902513be26fc3d180e0836f00dc4ea81e10242087401295b313be26fc84a85bf036d087622c806900e7272c2148eca806f07840908069006e26fc03989d11aa20872039c037137e0784090806900e608764f18029015e284c0054073858207944e5845f08464a2c07387b3219500de0f08073032a00da039c06913a235444f18029218e01ca0f0c1e113aa0ed41db89bf042f001400541e1842e078407083c1006e26fa0f0c217006e05fe4df83cf001640940214121920a40c4090821713c64b940bf89d1139656cc4df83b507960f040f042178052002c1db83c3079e275407090c9137d05fe482903102fd07864ea81b781c2534c01e417f8852455a090c911113605fc0ca89e3036e10a42118120836f3db44824195805205dc039417f80d22744246841f084a04864ea8fcb139501a6244848500be00947e589df13aa05fc4e8812113c600a460a90c700160c7c4df874100d2403c49a412182fe2744090868b00be00944ef856b1f962754244860b0f521d1436c902f040624ac49689bf11f6061c2e285a709720ebc00687a5032a4f744ee4195801a046c6e593ec82ff017c7e589d508fa122491f912d13ba039c0bb87b513c505de3ca8b5b1575048602f8fcb13aa122409089e300523054863800b063e26fc878900f00d1048636c902f125a23ec37f405f9396010c002836e80af1a2c347873b001900de101800500e500d620680e0804b) (ReplayFast.packedGroup 6 0x32bc65e82a7016e323a034ccc5004e32bca208069199102de1598cc680d3052437b8cc2804f32f413c8027198e0a1c1508c8f02924a740958cc3198a1bdc6644027998e0a7c14d8027197a1abc15d82b918ca323c05a803901aa204c7dc80691996198c05b8cc5229e48bc0c18683046902de9ea80291d65009e66480b719861bdc6638cc50572009a05bc2790286052463a82df18ca02dc42d881501aa00e464782e38572331a013c2eb197a323c150827917ca0a7c1718c65057e02d432d80d5004e203c9158ca085d732f464782a100723194171c2bb198d08d66478cbd068e0dac14a82350e1a332a16fcc75195e20fc66442d780ce029207fc2d701fd0b6e1ef8cfa85af3a8c1ef83dd1d190b56032800b02b207bc1b0840d0fb653bc0d1802f1ec909f610a85cd04f90b4e0d385d304f90b3e23089e6859b06dc8af40db933a036a164c7830359028e05181f8834b4e040d242c5842a009415242b1842a038a148c461052109b630b85f3020a150c2dc854c8473431c0394233897a002a0b8c1ff0c863fcc36182be811b06347ee8f7d02e20234015421f851201ca0efcfcb00e502260c780891ef90246abf802b02e202440d641bba04201ca0d0c76900e504a6094821e832f0c0419285ef1f9d05ae11c800c82cb53bc039407582d601d207fc3f700e5038e012811b04dd02e60af87130af608ca055c1e30539024e3aa83e280e702e40718073042a02ac0b240738172038cb15800b01fe01cc0498ae929b602ac48681a1115606ea049c0e3001602e4580873f2c5601cc0558559012600f42df890d1156077a049c0ab032e24ac0d080b9160203fc071800b00e6172c45d8afb0d1e1cfcb15896b005e45648bc95e319da3c8c7a884150d9e2b2c049815904da0cc415841df81c6002c07f81a1037745043668afc832f038c005868f01722c0439f80730b9658ac07f88d721f64fdc3b284e50e2612749da81968343038c005868f01722c0414e822f15f5038e05580e2830f199498540ff8156038c07f416584420586017861c81ff01cc0d0800b017203fc57e88f3160103fe05580fe828f088436640ff8172061c58040b9817202ac014800b0d9a088414e8afb035e225c56586cf028e2a3c03080fe828f040c0ef846b22d902e605c81cf01fd02e60b28147068e01cc0148afd0ad6002c0dd8717097a085430b912715d21d041de92531ee6434c85e80ff02c22414483847d094621bc80a879f0bc21e2c3c480b91d5905960398165151d06ee0558029001612f4110416583ca03fa0a3c073033e00a457e800b15b605f438d816502b21cd46f640ed8c22252a055c07303d203fa039ca2f00e603b45808029001602ac57e80ff03ce1f7454781470a6e2ba41db931324a5051e51780ed160201cc07f81e7151e25ac4aa40ab81fe28bc0768b010d9a181c4b5807303ce2a3c0c6943d0156415c0db8acb2baa2bea076ca2f00e60b2400580ed15f606ec36c8acb028e2bf4888815901fe55040f38ae92a522a3a0a3c2cd1252229c5178073058a157c164800b0fa21e1c3d485c1093e03fc6089393007a051c57442cd945e06ec36c8acb01da2bec16282c900161f443c3896b00e622bc80a92290f3e056438991112afe57cc57e95370226127c2ad80ff024e12146cd41bb945e01cc2368a2f00e60b142af82c900161f443c387a92422461420a873d0e8a2ba40a39139207a5274022810f80ce02a2076ca2f0fa21ea44b586d701da484420a8701037503b651780ed0e8a2ba42cc82c509761b5c039855f0592002c495892d21f622f427185310c4e00f40758acb17362a3a076c6d7145e01cc162855f0592002c3e887870f5225ac53d9087125a24c407380eb01da23ec44d8a8f15961c1411e94bd0d262ba407f8415007a551408742c5945e01cc162899d15f50b1651787d1036e00948af85f10be60b142a086cf059a4ff453d42cd945e176439e87450b7a064457442c9945e1f443d480730eb600bc43592cd15fa1c5ca79899d036e2bea055ca2f0052002c039814d06ea14dc57480ab01fd0b16517855d00e5043e0878ada8587012402980c6828f28bc81e815f028e2bf42e0834b0e26426a0a3c74d09a244440b6814702b20d0c8068000856f1a4402341bb82e62a3a0c3c6cd053a412457d40e381fe01dc0398a2f0052175c58087d901c62b2c36c818715d2154449688fb053600f40f28a8f033206ec2a680e7020a49a457d41bb8a96260c1104187a05e0ed40c3892b10e623f414d803c81c701dc14f40d18bbe444a03bc1bb010501ce039803d01fe021414d407380e601dc11080d1001621ac3e686cd0bb2474c5748741077603fc0308afd151e4acc91840d18442457c43587cd0bee1b342ec8073005244e45808ae901c62a3c8258adb1efa16e40d68171054901de039869300ee00a489c8b0115d21d14068915f0be6156415b8c2715f61b3c4a1854081a30a7415b8afa80ef1a4c03985590016171c2ec87db23a64364574407380ee027404f803d00e62b6c068854b0d260a7457d84bb056e002c85b88a7202a056489142b7805208bc58040d180e62b6c04e803d013e024434986cd10d654dc0ac80ff0f9a0efc57e871f093e208478c8f150eee002a039c0ff011202444b580d1031a04fc03940d18bb2027415b8cb301a10ade04f809d007a)))) (q (q (ReplayFast.packedGroup 6 0x1c41cd8f868257066c2de875502810446203800081d328a48ec8a348197004c11080a301964764061801304422ebc06f40cb8186004c11081b7146a07a408c40c9934e01ca063c0df0db60462061c0c70026099c1328253004e06cc01e818323a6582c0d68c511d8218b406140c78602004c1338265004e09dcb058191031e092431681ad01870644029878324922e940658064817b09ec64582571c11029e471837f00c9016e6ac8dab024a337a02ac17301b9012e06f86d901e5004e051805b0a96009c24e804b009e014c009829d0536050c01e86930e0e23dc45790150a424674288871302325364206827f1486193433280a68027028c2a5849d00aa012c029804f00b6152c013849d060202f4389866904fe15c43038013057e3f9c061800b005246940fc806502b210340e180df01e612dc06e40138cd209fc389830100a6009c24e949b0026469400580c38fb6473409640138cd209fc2e680530092004c008800f00ca103406f80c300fa03dc161911301ba511c98780e9046e3602061cc9906d2321a05ec04b00bb014c013819500a6009c1bf404b80b6009ca2795370c6a199433486070b9a416c02582bf00ba1034203806500e605d40b7828b051200ac05e814d025e07a406381110185031e061828b0d9642e41f589bc817b009ca2786650096016c02e840d0c9a451414d8143007a1a4c053cd671c864d646db405daa6e1734303805d053a0a6c14f81190c3200f406f87cd0db62da202ec027289e199402582bf0cd254dc2e6860720b615c431a8631228a152c24e814d134201940ba932101ee172403e805d00161f6c34787071152139202ec0291f320fd497980c922ee0fcc2998b6103c60372025d44f0cd254dc2e6860720b615c4332914500b6152c013849d019e052495f814d1fe602f40258525115e23dc45890fb003226840328175014e03dc2e4807d03c6137409a80dd09724e6c3678b66809700642e6860720b618d4317862d0fbe1034203806500e605d43ca80a7009600bc3bf85b7117e4f3418082e900b9012e7ad804b026d030e0f38a2280b7030c02d854b093a031c00086650d864c2ca3882af289e0124095830101be04c4347800b005207e407994370db25382098c0df00a60124008800f026201f407b82c3288e436c28b41319962335c66982c704d6328a095c03d0fae1a4c03f8cd2818f0534061c05b093a0a7408c84bb12120a7c36d80de80b7152c24e87df00b60a6c01e8693286e537a02dc05b0092513c332800080b7152c02d80c3000207a433294730d86513c13f86b1001e004402780530ae2181c3028c670602495406381c303aa28a403984190262351a061c1e9004e152c02d87df19b22f9c180861102561a3c005802900020aec3328fe72616319ca278cd70186003c0299325018e4952095c54b093a04ac66990fb04d623e4750405b8fbe127402ac03d0d2601fc9cf812a804f19b402a944f072e19b402a827d004e019402d81b704423f5430381630052002c93a87db02a2056420682cf02db04648ec80de82c703ac206815185720002075c0f320920462052c00b0e3207cc6f18ed7081a058a035c6850879016e7ea86070cda0154a27805b04ce457a02dc0271fd619b402a944f00d6016c005406b9faa009c7f5866d00aa513c115816d0f06181c00f806503f61d6c38c80a500d63b5cab381ee80d700bc016806502b210348af8c2d01ba08840db81192ace582c07581ef00d63682052c0270fb6019438c875b1fd619b402a82d31faa513c1158783080a244c2748f031eba06dc13181ef05aa4ea415b86ee80b7007c1118c51059217fa013cfd5174a009a02cc46300e5009e3368055289e3f540a3805b1faa084c014803d004e05448248fd5007a080c396866d00aa513c120840502fe03dc08c807b077206dc02c80fb05ea02920bfc66d00aa513c1e58a35036e0e5a0a8c0f3079628ea013c66d00aa513c1cb931b036e009c03d8a3b133a28d202dc213007a00c40058151007a0e5c9ad931b004e1a44098805a82a319b402a8fd5289e051a095c4df0b2e1392057c1e301ed01b660e81ea804f02bc1718007998e02bc15d8c65000e2f2c0134007804e02bc1578caf191e001c6658cbd06d6195c15d8c65007208442ae8cc310763f4405a812b025e01b46648539032d01b605782af195e0aec63280b5197a001c6658c8f06d6195c01c821110763f4409582cb17c61ab465f8ca1050a01b41ed83e119722e441ca91e925e504ae05782c105de0a0c3568cc8815f54ec6634007998e009c00382b905660d6c14340078cc6001c1c18cae800f323c3318cbd05420aec6328039016a001c65c829507c20cb40a88c810d861e0c3558cc104620a12004c813101e3ee47e886210421001e64786630d861c341008cbd05420aec63280b504f2198c01386370d561abc6648009194202bc66286f71986001c41d8fd1050a0b7c16583db05ce414465f40078d6218dc01c8007245e092c3498347081a04bc82a817f09da02de0db81a2815f198c05b887a80131abc6648cbd054218dc10082bb18ca02d43318027058e2f8c42b8fb9001233142ae8cc3015e0d1c95580b78eee1f940fc8ccc815f4c8c601824b2bee3302034c6b51ffd009e0348027195e0abc6634069816e31940348027195e02bc66340b7804e) (ReplayFast.packedGroup 6 0x15740f3801b133a011c203847d026a2a540db802522be3b742f98a62808f028c00d8085133a48a4491889b091a105420e821f026a036c1668a94806f00a454d8135047a49840ad961115e9006e039808500361a4c02381e9006e28ec092932514524e6c86785508037157403981e9024a00dc51d899d146a024c00585d70d1602140db8025001a0604013809b000238fc20686531de2096c01e820b04d2211473a88910035026e3329473261602ca049c68b0eb61a3c0178215036e00947aa8913001a1b4c0c0403783d204944a280730d161574042802900161a3c3488215007a061c0bb80590122047c0b98a2901d206dc012800d006e026c0498a2d031e107c76e417783d200a40058125030e101c930891f124623ec44d939b0d9e56f4516818f2aed04960e787d9147501ce2ae8b2b03d2079c51181df145a028c38388f510c240c49c98a3b02ee04940648073145209e436780e705b1030e06181b0832b1b3458340838822020a036c06d0015063e84c80f7077a03ea0c3d53101ed060610a827080e7164c039405587b601520bfc22d00e501de1ed8076812f025c0394017802e01ca066c0cd00e505f61ed81b482ef05dc0394003800601ca0bdc3db03e905d61ed81be82e72aec039416f957a01ca0b4d23f00e505560aa807282cf0714039411f823e01ca0b1c3db067d05761ed818082b70f6c0bd415987b6059a0a9c53d00e505468a98072829b0f6c0ac414387b634ea0a0c3db02a504f622e8072826f0f6c9794135ab6601ca096c3db280104a69618072824b562c0394121a40601ca078c0f100e5045e09e8072821f3b940394101a25a01ca07cc97700e50396a12807281c31a1403940dba54201ca068d20100e5032e8648072818731ac03940b187b6056a056c3db0ee502a63cc8072814b071c03940918f2a01ca044c1c300e501fe1fe807280f70fac0394079865e01ca038c3db01c901ae2308072808b40f43a68045122a02a2033c0890121017e0be80a480a3101c206807300ca0a340d2404f851a01ca024c02902ad00ee0d3809f04dd00ce10a826e804330840534013851601ca007c02105c2004c0078301053e001c013803d0aba00cc44292c5057e1b349c540338d9a503a010c02106020a7c0038027008e00cc01d8d7d00161a4471e827304be522a01dc02100260c0414f8007007609cc12f8207049e522c6c3403b8242004c0038021041100ce051829f000e008401380331afa049c5054033800e0a7c180800f0042009c0098217040e00cc01d80490576013c12d82511cb1013e6d881271ac1012610e82088077097c98487752b4a02a2019c9131c8239dc98482510da63d3a010c55d053d004e14f800705ce0b94009855f055200cca5e802080670b9c003829f0026157c15485572bba0142010c05103ce0af2009c2dd05ca003c180829f000e004c15d802100ce043c12f803300e64a841488156806755d479a83df1d4d0086173800700260aec14f948b1b65004e16e800f004e0afc332944f004e0b7415f8665001e001c0098ff50b0a161c30b401385ce001c154802705ba0afc332800f06023fd41208021002600f2010c00f004e0b7415f86651fea0b9c00382a905ca07f4180829f00ce0b5ca38900d048e21440fc8131006601cc2038f231c5e37a4017802122220382019c6651fea15c4950868528f1004e2bc82dd05ca0b9c0fe829f058204a410380f9007601e468283d919f601ec03982812542215c82d8823006605a436e840d0345003e180829f000e009c007804f0092014c00982e705ba0afc2ae82071a0a00f403d807f00660aa401481d328e20344123403b840e0b6c07c403390f6002c3488db1024a3582009c027000e0a7c180803d0092157410b8206800f00ec00380130196099c132802705d2060a003c01304ce09940138183000e032c01382e505ba0afc01985fb0bfa314c05883fd00e60f7c040403381960b9401382e700260884133826500660e3402f403380e2032c1728027000e0b7415f804f0066004c11080c3036e099c13280ad005e01ac095810103c6036c08b4101833a0402095c47d295901ae0138007057e013c0fe80710196004c133826304ca094c3a6823f02563e642de94ad0cd23854396839b00d60562056c027000e07f406580c30026099c131826504a600a405694ef047e53443aa8073295a188c5ed83df07ba101c33482610736062c74540ad84960724a314071800e032c06180130442099c1328027007601c409682e505ba057400080ad026a33d412e8e48826b3cec678847f00f603da056c6f5124a33bc754847f0f560f7c03d8073015a0402096c21919361bd4443830c80e30ba405182188077011c06540078196009c0098221060200f41578187000e15c49c685fd0bf6030c0db826704ca2fb4348800b005204c4038812d00e60b941fe400781960c040038029007a00ec03980718026088406581b704ce09940138187057601c41738131080e319a098c119133a03ca038c5891936101c0d1403b807a001c01486650196030c009822104ce098c1328253004e0a2415d86c30d6200ec0c182e505ce0fdc53380710b7a0e740f88973267504b664d81e903a5001e06580c3002608841338265004e002c00383010195001e01e80310d22060c00382bb05ce34f40928d9c80e3)) (q (ReplayFast.packedGroup 6 0x76c03c86cd042a089c047802501be06c458381610be617d42fb80e70a824f344d287871f4615bc494892f00ca4054417879f03a21c4c0bd811710b20cec93e40238f52028c00d80dd0046037c02593fd1f4501e62ae855903b60854083808e8047006c06e87a9004603ec0f891bb2062078c03c85c91f52046414e86cd02ae2c1c2f9856b144217ac04340798036037401180fb0f5207c48dd89290f0e40543cf81e30e2624b447d8f8b042a08840a38b070ad617148f284b900f212741cb857f02be029a03cd21d04e1008e0118077003603740f1829e8047006c06e81390f521e1c00b80650ade01f40ca40178f52005c03c81a101ca00bca9d8023052d01f62b78b07015603aa00dc139033e1ea400d80890102157421680df2a52045407d815b0e8a1f448ab807702ea24a449588af1f16405446b90fb006e1c4c045800b0bae023c2e4807d0126001c9da8b07248601be24f80b900dd024e08a80810aba153410395f10325023e0db86170be60a8a045c19f0eb6063ca6d802f036e3bda040c1050102180414e8df304d9022600d878f0f52046404480fb0332022c06f8159011e024c07381d90bee089c3e891c281271f4496c408b8a22182c82093e10372039c1f488b92816412458340898232076c3d481a30036072c3a2842f014644ac3d9859d0986267404985110f1e07b44518831037a022a00dc1cb0112077c07d801b0102046404980df02060402049c7450f5210e404980a324463ea48958929125608840a384c1202a21cc0b08b07170e07b43ad822f106a1e1c38e88ec81271ea42eb82152c563ea2040c29d020a425c136401b83be03ec3d4808101be006c21c87d113fe4842047c7a9026102060b4813080f7069c15240758026045a039cf01090a0002031c0532a6d016e041800680af078c113404f804a06dc0c0404da6b24d5c05a811d027e2e8c05e40459d4a358471e80b526ad01069da818a807f046c05940378f1a1e7a015c03d00161a443ed87670aba43aa011c2dd05ca03fa00ec1b70165006e001804a803300940c040158bae17449498f988023105406140038aba007400d8085006e01141098041002a000c042830100222ed431b862f042617645d29509089201d47fa802b051e0064088840700e2050c15d8f051e1a08a46a38f0702be01cc28e9169036d00660708096802317640c69067089201d4047853b0056042c01f4003810a00740228213002a0104180801b006e15742ec801900060aeca4d866326f60ce4008802b00463e2429d803f94e600fa011c011003a021400d80450032000c3318abf02be501c109837b0cca3ffc316801500820c0401b87df0aba17645da81f705a2008c031824904ee007cacc87df093e0d642428eda8047002c017805714e63cfa008c01d003617642244003810a00740228213002a0c0400d80370fbe17640888011057e004c0018c2d176a008c22494468047016c02681f701a600bc3a6872a8023011400d811101f2021400e8213002a010418080370fbe1764156804f0022029406080bb0242045c2fa807b2502152400381b70b6e05e4406800b005e12f40398f608033021400e8045042600540208301006e006c361811100460ab40278019002202ec066833d024201ee53985ed1b71013e00e8045003654247f94023808a006c361811101f2021400e8213002a0c0401b85d9057e004c0018c2d176a11240159447158201ec02d40158c6a008c00a8170808300740428301006e010431e86430dd5010601b801d010a0c049e6930b000204443ef86cf273623dc4d2801b008a010402784330cee121477c404fa79a084c2ae8637009e1fc4067919f0e264dec7f980a50176048404b4041a02a22bc18089a5279a1bbc109855d0d16015c0059111008218dc05487f1019e467c389937b02de17fc3bd8ff30b7602ec70b811e808310cc02086830e2609dc8ce879f003e127c3c38b1c80e72b4c36c8b1c808b00dc3ef855d003a006c2ec808500ca1034000900d008a002c039871325261ca43d385710c0e1ee47f38917123e248c81888fb11364e6c383868b01021dc418086070ae201941a985d914e6032c049819109a250f42de84cf01c202c40a040cb8fbe4e4caa2841f15ad024e57a86d91591020620687df05fa0704a2e82051c7101ce032900d0bb2517447183551ed63e6413a9138808b1d6c38c802f25523cc201bc02900160114000803700ca4aa41e187191dad00de042801d0426006c0228001201a00dc014800b0fbe01845d295091b9201cc11c8537026d01ce014800b15122a5c8ec84bd152a007c023c1b705890116014800b0fbe007400d8407081a08e403280cb03ce12145d28a8d152e12f4929815f045500de00e80850601007600e812e806b011489c401d8aba00740f3803d00161a443f0801b16561c1c09a82b4803b00f400d80a3003a157c34981e700520214595813515361e1c38388f511ee40c480a901f245201cc01a401d81461d6c01e801b0bb2067c0428047077e0ecc032801d2222079c24284812afe00dc2ae92290f0e26740008917123e51c481888fb22ae1c1c39e85990d1617fc04087130c921ad40398093047a32cca978a9681271d6c0cf801d005205f45778f89011901ce0d081351519011e01e801b014600a40f38047153600dc2038134808f) (q (ReplayFast.packedGroup 6 0x3c34586c30d6651c4042829b09061f5c014801d15ae0a4c568401b813e250c01140178006003a008c00f0006021414f800f0006020400894710fbe0c9400b8a7300520324ade84070ea20574491889b091a003c005800300da063c04e8c2c802f003c00187df010a005c20387511daa247c47d86ff05360ae401e825b1c69005e0079471000602140ef80091daa0a6c15c803d048638d41268e6a8013003c0018085090a103415782bb05723a646a08e27007202d400480d48023003c00187df010a00040888073090a11f414f8ee100b2106c5398efc801f005c00880f30052002c00786cf003e1b9c08c80a30a22225c00d8b6d01ba00ac29181468037003c3678017002203cc00f802900161b9c08c8897014605540328083003617dc2918226803f005c01681df0146037400f801101e6005c0168029005e08540db80250d9a185c2f885f727520344032873500bd00be00880f3002e00b40ef80dd0052002c25e8b070ae21734366810f015e0a72016c01101e600a4005802d160e170c2b580df0fb61e340c584bd006e469c10a8917093a00bc08c81b7004a023c15581d7006500be00b801101e647643048227224e05ea016c00f0d9e004407980290016181c051802f023205b444b8226801f004407980290016005cade81650146037401a81190a2200ac303800f01be05b40d782268057028c583818b0ad647aa007d4d1005a180c2fa816500ee003c05180290b9a00ac9da856d220600f43898031187647aa01ac01101e6005c0b280a30052002c017801101e6005cade80dd01460594014800b160e062c2b584bd23d6143c00e402f80ee1b342a581b7000e1a3c9da87070e2623dc80a80368057181c2e68165001e3efc2c680ad2769007e06f80c50231005e05180fb002203cc014800b0e82005c00f85c70d1e12f458385710b9a181c0a980770056185c00394c28057441401b401f842a00440798029002e00ac1ba8025036e09b42ae801f1de2026c097818104ea00ca00fc00b031e01b400f8c2c8057085407d801101e600a40058741002e04e40ed802f01ee063c2e5802b08d600d401d85b30e9e010407680f100ee42cc032804300023b841ee92852ba63ada021c0ed0052415c10d820d1b9204da020c5b708d63bc477b8ecf1dba54ec3db87bb02e6003c1ef818100d23a4a01dc017002203cc23581db005200ec778944524a23bd433280408077005c00880f308d6046409c80ed007611ac0008ee1187a148c0789057250a1b3c03b814d07ba086c3e58eb7025a1e440568162807703ec00880f30052002c3a0953b288a4944003858b0cce010458391a9014d00d6110810327c900ae0ed816d04423bc4a38802a805f005c00880f302721c04616846b02da027a00bc01701b900ae08c81db002203cc014800b01be031c19281af04423bca00dc091043e01ac03f4017814603ec00880f30052002c3a0801700362c1c0c584bd0b8608540db86170c3a17cc00e87bb0f7a1b9c06f8437064600f4015855d01420ac4021849d0b2900ae79a94451e6d006e00880f30052002c3a086cd0a960a740db81e30b8e1a3c07b8ba500ca0ec4a154017814603ec00880f30052002c3a081890c1a076c08c80170d9a181c00d814700ae05b407b8ba500ca00b4041887100b6087c03581672769006e28885c70d1e12ec7f4849d276a1c4c3b28905120e233480a85e50f3d005e08c851103b6028c00880f30052002c07d8189160e062c2b584bd23d6005c11082270036037c21b9189123252d200dc06b01b6087ca9d8ef1053201b200bc0a3031604642888b070ad647ac00584bd002203cc29181e302da1b3c07b812918a2007c036802a8023006c07b80110f1e1ea430581f900ee005c2ec802f00763ebc818917f241643e408c80df01f64a8c06e805502f607843d787b1036e0a742d286cf03a2039c1128301006900ee3d48017005e004403b81f90272006c07b8917245205345d28b07007603740d5811900960a7403381dd01fa035c28c9117053e3dbc2a1868110b1012e00d80f70f52005c0088917245205345d28b0703f200ec06e81ab023200bcabf878f0f3e1c4caf988c3115a22942ec81390aba10b406f805324861704037403b803603dc3d480170022245c914814d174a2c1c017957f118604e40c68c2d19c6057c921809f011a10b408480de802f006c07b803b0bb2005a01dc01b01ee177c3d481f900221e3c30e92cd160e00ec48b8921206245fc46590f9023203ec0db961f207900ee2a587a903f21e3c3cf87130095004601d85d90022005e3d4800b02c200bc9668b07097a02dc05f40118076176409c87d100221ea403c801702a21d3489c903d037606a42b880eb0d9a009401a829c80f300ec2ec801100f204d406e81390f0e1f443d480fb03e2412c80e818900ca24a4496892f206255fc5d288af202a22f44178b070f3e15ac38995f300f604640298a210b82374c2f5850f03a2021c093829c80f70fa40e6904480a7044c047404b8ef643345fe82551ef900ee00d80f68023006c3d480f7009607e43c38011242224a4496901511f61e7c389939b003603dc03e809f0442051c0d689430076014c03d407d803603dc2ac917d13061bf4005803d0d1602741e34023801a001c07a401b8f52006c06e81850146008c2a5855d0ab2) (ReplayFast.packedGroup 5 0x780850006001415d82ad000204442068009042a005c0a480d701b204ec0a28007044e0194047826f0a9e05fc4bf81228013156400b8007801e021400282bb000205242428ef0800b003c0018085002e0a6c0028007007a003c01482730ab2002416087df0d261c1c59588f711f2405446b800b236e146c1e680ef00ca1c4c774813d276a3f0a003c00f000a00a404280170536000c0088221007a002c34883cd0132120c777804f00c204ca002c00f010a005c14d8003001200443ef80050442085401e80071536031458c82b1027e023a003c00f042a00243ef87870aa21b64494892d202a23ec3cf86ff0e261a2c348818120e2002a002c00f00121f7c2ac85a1001e021400b829b0006002400887df1536031458c829d000a001c00084850131001ea388014800b003c00b80850ab2002414d820f0fbe004454d80c516320a7401e800305823d3c7a18f1b1ac251c415782b9094210343f8804d1c79000e0078003001e021400386cd004e001413f80630cd2029a002c00f010a001c3668027042a00340098005012a027c8f880208027009c06c8e151bc2006c010400d801e0034042829b007a085400386cd004e00241608011027e04ec9c3940f27160a940c1946302d604ac1c682bf04760912006c00f044e17dc2fa85f3042a021414d8007004e023c01f8025013604fc09d800d00020afc32f867700a21a8a004c00f00220214004854b0aba15642a782150d9a187414f8ad11512023c0128061027e0034005804701c61ddc02e4009801e004c0678019001202140018149028a0a6c5058ef119ce096454f4013801e02140048001081a00645638013004e07ec088801100062a2400e8061001600a400f8a2900ce4444052807515a617d424f8226803f07940074013801e0024000840d00322b1c0888011010a0afc0ff801300062a24030800b00ce579200ec00f0002121477540198032003a004c00f001200660428017053d005632d87d68013003ca38800926161abc19286eb0cc6199432d801500060a7200ad3b515a6006401482328013003c004864d0cce198c332865b276a029c569815f002a04340078003010a0abc15d829b007a01143488693001608548388180802b003c001829d044254b45684009801e00542fb801700222a24030801f001600a40248ad7053a2b44539800924b5005600b801d0d86003c0088a890d6a1ac48068061001600a42eb801f00fe045c0a780d3002a1dfc303899e803f003c0088a8900c2002c0148ad7176a101c0f280712a8228a47838ac90296559a00ec00f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35556 : (runProg 6 (evenMask 217) (s35556,get4 s35556 0) p35556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h38 h56 h62 h78 h88 h92 h94 h102 h112 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s35556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4812,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1518,Z6118,Z1518,Z1518⟩,⟨(R u109 Z2326 109),Z7406,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z161,Z3591,Z161,Z161⟩,⟨Z1064,Z5046,Z1064,Z1064⟩,⟨(R u16 Z1631 16),(R Z6754 u92 92),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2613 113),(R Z7562 u54 54),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z333,Z3843,Z333,Z333⟩,⟨(R u88 Z1228 88),(R (R Z5147 u14 14) u78 78),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1883,Z6896,Z1883,Z1883⟩,⟨(R u56 (R (R Z2863 u24 24) u54 54) 56),(R (R Z7765 u54 54) u92 92),(R u56 (R (R Z2863 u24 24) u54 54) 56),(R u56 (R (R Z2863 u24 24) u54 54) 56)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4164 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1360,Z5362,Z1360,Z1360⟩,⟨(R Z2178 u46 46),(R Z7078 u54 54),(R Z2178 u46 46),(R Z2178 u46 46)⟩,(R Z3103 u92 92)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,Z4886,Z930,Z930⟩,⟨Z1578,Z6418,Z1578,Z1578⟩,⟨(R u49 Z2491 49),(R Z7447 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z186,Z3633,Z186,Z186⟩,⟨Z1100,(R (R Z5075 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u38 Z1743 38),(R Z6796 u92 92),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R Z2675 u120 120),(R Z7608 u54 54),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z352,Z3878,Z352,Z352⟩,⟨Z1255,Z5194,Z1255,Z1255⟩,⟨(R (R (R u38 Z1964 38) u46 46) u54 54),Z6945,(R (R (R u38 Z1964 38) u46 46) u54 54),(R (R (R u38 Z1964 38) u46 46) u54 54)⟩,⟨Z2970,(R Z7785 u94 94),Z2970,Z2970⟩⟩,⟨⟨(R u16 Z576 16),Z4480,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1408 u92 92),Z5522,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2222 43),(R Z7135 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u62 (R Z3181 u46 46) 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z983,Z4927,Z983,Z983⟩,⟨Z1594,(R Z6569 u94 94),Z1594,Z1594⟩,⟨(R u113 Z2516 113),Z7478,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,(R (R Z5096 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u43 Z1801 43),(R Z6841 u92 92),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2731,(R Z7703 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z386,Z4048,Z386,Z386⟩,⟨Z1304,Z5235,Z1304,Z1304⟩,⟨(R Z2043 u111 111),(R Z6998 u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u43 Z3009 43),Z7817,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z659 109),Z4735,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1425,Z5651,Z1425,Z1425⟩,⟨(R u43 Z2244 43),Z7172,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1014 u24 24),Z4981,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1613,Z6716,Z1613,Z1613⟩,⟨(R u113 Z2552 113),(R Z7529 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3767,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u88 Z1177 88),(R (R Z5120 u14 14) u78 78),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1861,Z6860,Z1861,Z1861⟩,⟨Z2828,(R (R Z7744 u54 54) u92 92),Z2828,Z2828⟩⟩,⟨⟨Z463,(R (R Z4136 u14 14) u78 78),Z463,Z463⟩,⟨Z1320,Z5311,Z1320,Z1320⟩,⟨(R u112 Z2080 112),Z7022,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z3067,(R Z7850 u54 54),Z3067,Z3067⟩⟩,⟨⟨(R Z776 u111 111),(R (R Z4765 u14 14) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1471,Z5842,Z1471,Z1471⟩,⟨(R u45 Z2304 45),(R (R Z7253 u54 54) u92 92),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z904,Z4823,Z904,Z904⟩,⟨(R u62 Z1526 62),Z6210,(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7418,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z172,Z3602,Z172,Z172⟩,⟨Z1070,(R (R Z5059 u14 14) u78 78),Z1070,Z1070⟩,⟨(R u16 Z1641 16),Z6779,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨Z2626,(R Z7584 u54 54),Z2626,Z2626⟩⟩,⟨⟨Z340,Z3860,Z340,Z340⟩,⟨(R u88 Z1233 88),(R (R Z5154 u14 14) u78 78),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z1887,(R Z6908 u94 94),Z1887,Z1887⟩,⟨(R u49 Z2902 49),(R Z7771 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4180 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1371,Z5379,Z1371,Z1371⟩,⟨Z2201,(R Z7091 u54 54),Z2201,Z2201⟩,(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,(R (R Z4907 u14 14) u78 78),Z934,Z934⟩,⟨Z1582,(R Z6434 u54 54),Z1582,Z1582⟩,⟨(R u49 Z2499 49),(R Z7451 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z190,Z3654,Z190,Z190⟩,⟨(R (R Z1118 u24 24) u54 54),(R (R Z5079 u14 14) u78 78),(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,⟨Z1771,(R Z6802 u54 54),Z1771,Z1771⟩,⟨(R Z2680 u120 120),(R Z7623 u54 54),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z357,Z3882,Z357,Z357⟩,⟨Z1276,Z5199,Z1276,Z1276⟩,⟨Z2006,Z6956,Z2006,Z2006⟩,⟨Z2986,(R Z7790 u94 94),Z2986,Z2986⟩⟩,⟨⟨Z593,Z4552,Z593,Z593⟩,⟨Z1412,Z5550,Z1412,Z1412⟩,⟨(R u107 Z2226 107),Z7146,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z988,Z4941,Z988,Z988⟩,⟨Z1601,(R (R Z6586 u54 54) u94 94),Z1601,Z1601⟩,⟨(R u113 Z2520 113),(R Z7483 u54 54),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3712,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1162,(R (R Z5103 u14 14) u78 78),Z1162,Z1162⟩,⟨(R u107 Z1818 107),(R Z6845 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7729 u54 54),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z4052 u14 14) u78 78),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1308,Z5248,Z1308,Z1308⟩,⟨(R Z2048 u111 111),(R Z7002 u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u107 Z3031 107),(R Z7827 u54 54),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z665 u78 78),Z4750,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1429,Z5669,Z1429,Z1429⟩,⟨(R u43 Z2251 43),(R Z7198 u54 54),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3262 u111 111)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3555,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1021 88),Z4993,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1617,Z6723,Z1617,Z1617⟩,⟨(R u113 Z2556 113),(R (R Z7535 u54 54) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z308,Z3793,Z308,Z308⟩,⟨(R u88 Z1181 88),(R (R Z5127 u14 14) u78 78),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1866,Z6871,Z1866,Z1866⟩,⟨(R Z2834 u120 120),(R Z7749 u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4144 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1324,Z5330,Z1324,Z1324⟩,⟨(R (R Z2098 u102 102) u120 120),Z7029,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,Z3075⟩,⟨⟨(R u16 Z794 16),Z4772,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1490,Z5998,Z1490,Z1490⟩,⟨(R u45 Z2309 45),(R Z7259 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u112 Z3309 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z908,Z4837,Z908,Z908⟩,⟨(R u62 Z1537 62),(R Z6310 u92 92),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u112 Z2475 112),(R Z7435 u94 94),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z178,Z3613,Z178,Z178⟩,⟨Z1082,(R (R Z5063 u14 14) u78 78),Z1082,Z1082⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R Z6784 u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u56 Z2646 56),(R Z7590 u92 92),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z344,Z3864,Z344,Z344⟩,⟨(R u88 Z1241 88),(R (R Z5162 u14 14) u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z6913 u54 54),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2942,(R Z7775 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z548 107),Z4244,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1384,Z5402,Z1384,Z1384⟩,⟨Z2205,Z7102,Z2205,Z2205⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3469,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R (R Z4911 u14 14) u78 78),Z958,Z958⟩,⟨Z1586,(R Z6498 u94 94),Z1586,Z1586⟩,⟨(R u113 Z2508 113),(R Z7456 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3674,Z194,Z194⟩,⟨Z1127,(R (R Z5087 u14 14) u78 78),Z1127,Z1127⟩,⟨(R Z1779 u102 102),(R Z6809 u94 94),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2712 113),(R Z7629 u54 54),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3886,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1283,Z5207,Z1283,Z1283⟩,⟨Z2021,(R Z6967 u54 54),Z2021,Z2021⟩,⟨(R Z2993 u126 126),(R Z7796 u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4580,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1417,Z5576,Z1417,Z1417⟩,⟨(R u107 Z2232 107),Z7158,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3235⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3512,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z993,Z4946,Z993,Z993⟩,⟨Z1605,Z6609,Z1605,Z1605⟩,⟨(R u49 Z2525 49),(R Z7497 u54 54),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u38 Z251 38),Z3719,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1166,(R (R Z5108 u14 14) u78 78),Z1166,Z1166⟩,⟨Z1833,(R Z6850 u94 94),Z1833,Z1833⟩,⟨(R u56 Z2790 56),(R (R Z7736 u92 92) u94 94),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4120,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1312,Z5261,Z1312,Z1312⟩,⟨(R u38 Z2053 38),(R Z7007 u94 94),(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨(R u107 Z3041 107),Z7836,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z750,(R (R Z4754 u14 14) u78 78),Z750,Z750⟩,⟨Z1433,Z5710,Z1433,Z1433⟩,⟨(R u107 Z2271 107),(R Z7217 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u62 (R u56 Z3266 56) 62)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1028 88),Z5009,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1621,Z6730,Z1621,Z1621⟩,⟨(R u49 Z2579 49),(R Z7542 u54 54),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z318,Z3800,Z318,Z318⟩,⟨Z1185,(R (R Z5132 u14 14) u78 78),Z1185,Z1185⟩,⟨Z1874,Z6875,Z1874,Z1874⟩,⟨(R Z2838 u120 120),(R (R Z7755 u54 54) u92 92),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z499,(R (R Z4150 u14 14) u78 78),Z499,Z499⟩,⟨Z1341,Z5342,Z1341,Z1341⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7033 u54 54),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3079⟩,⟨⟨(R (R u16 (R Z803 u14 14) 16) u48 48),Z4786,(R (R u16 (R Z803 u14 14) 16) u48 48),(R (R u16 (R Z803 u14 14) 16) u48 48)⟩,⟨Z1507,Z6034,Z1507,Z1507⟩,⟨(R u109 Z2314 109),Z7269,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3384,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z925,Z4865,Z925,Z925⟩,⟨Z1574,(R Z6386 u54 54),Z1574,Z1574⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),Z7443,(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z182,Z3617,Z182,Z182⟩,⟨Z1091,(R (R Z5070 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6789 u54 54),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2663,(R Z7594 u92 92),Z2663,Z2663⟩⟩,⟨⟨Z348,Z3874,Z348,Z348⟩,⟨(R (R u88 Z1251 88) u120 120),(R (R Z5177 u14 14) u78 78),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨(R u109 Z1931 109),(R Z6937 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u62 Z2959 62),(R Z7780 u94 94),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4384,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1399,Z5496,Z1399,Z1399⟩,⟨(R u43 Z2213 43),(R Z7129 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3473,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z967,(R (R Z4918 u14 14) u78 78),Z967,Z967⟩,⟨Z1590,(R Z6546 u92 92),Z1590,Z1590⟩,⟨(R u113 Z2512 113),(R Z7460 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z218,Z3682,Z218,Z218⟩,⟨(R u88 Z1134 88),(R (R Z5091 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1784,(R Z6829 u92 92),Z1784,Z1784⟩,⟨(R u113 Z2719 113),(R Z7695 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z380,(R (R Z3979 u14 14) u78 78),Z380,Z380⟩,⟨Z1292,Z5224,Z1292,Z1292⟩,⟨Z2032,Z6989,Z2032,Z2032⟩,⟨(R Z2997 u126 126),(R Z7808 u54 54),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z618,Z4620,Z618,Z618⟩,⟨Z1421,Z5610,Z1421,Z1421⟩,⟨(R u107 Z2239 107),(R Z7167 u54 54),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3241⟩⟩,⟨⟨⟨Z88,Z3522,Z88,Z88⟩,⟨Z1003,Z4976,Z1003,Z1003⟩,⟨Z1609,(R Z6674 u54 54),Z1609,Z1609⟩,⟨(R u49 Z2532 49),(R Z7525 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z285,Z3739,Z285,Z285⟩,⟨(R Z1172 u24 24),(R (R Z5115 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1856,(R Z6855 u94 94),Z1856,Z1856⟩,⟨(R u56 Z2796 56),(R (R Z7740 u92 92) u94 94),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4128 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1316,Z5276,Z1316,Z1316⟩,⟨(R u56 (R u38 Z2061 38) 56),(R Z7012 u54 54),(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,⟨Z3047,(R Z7844 u54 54),Z3047,Z3047⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4758 u14 14) u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1439,Z5758,Z1439,Z1439⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z7244 u54 54),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨Z153,Z3581,Z153,Z153⟩,⟨Z1042,Z5020,Z1042,Z1042⟩,⟨Z1625,Z6740,Z1625,Z1625⟩,⟨(R u113 Z2603 113),(R Z7557 u54 54),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z326,Z3828,Z326,Z326⟩,⟨Z1190,(R (R Z5139 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1879,(R Z6880 u54 54),Z1879,Z1879⟩,⟨(R u56 Z2848 56),(R (R Z7759 u54 54) u92 92),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4154 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5352,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2155,(R Z7072 u92 92),Z2155,Z2155⟩,Z3099⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4793,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1514 u94 94),Z6070,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2322 109),Z7398,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z883,Z4814,Z883,Z883⟩,⟨Z1520,Z6182,Z1520,Z1520⟩,⟨(R u109 Z2327 109),(R Z7407 u54 54),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z162,Z3596,Z162,Z162⟩,⟨Z1065,Z5055,Z1065,Z1065⟩,⟨Z1632,(R Z6755 u94 94),Z1632,Z1632⟩,⟨(R u113 Z2614 113),(R Z7563 u54 54),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨(R u88 Z1229 88),(R (R Z5148 u14 14) u78 78),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1884,(R Z6897 u54 54),Z1884,Z1884⟩,⟨(R u56 (R (R Z2864 u24 24) u54 54) 56),(R Z7768 u92 92),(R u56 (R (R Z2864 u24 24) u54 54) 56),(R u56 (R (R Z2864 u24 24) u54 54) 56)⟩⟩,⟨⟨Z512,(R (R Z4166 u14 14) u78 78),Z512,Z512⟩,⟨Z1361,Z5372,Z1361,Z1361⟩,⟨Z2195,Z7081,Z2195,Z2195⟩,(R Z3104 u92 92)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3415,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z931,(R (R Z4904 u14 14) u78 78),Z931,Z931⟩,⟨Z1579,Z6422,Z1579,Z1579⟩,⟨(R u49 Z2492 49),(R Z7448 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z187,Z3644,Z187,Z187⟩,⟨Z1101,(R (R Z5076 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u38 Z1748 38),(R Z6797 u94 94),(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨(R Z2676 u120 120),Z7611,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z353,Z3879,Z353,Z353⟩,⟨Z1257,Z5196,Z1257,Z1257⟩,⟨(R (R (R u38 Z1967 38) u46 46) u54 54),(R Z6949 u92 92),(R (R (R u38 Z1967 38) u46 46) u54 54),(R (R (R u38 Z1967 38) u46 46) u54 54)⟩,⟨Z2975,(R Z7786 u94 94),Z2975,Z2975⟩⟩,⟨⟨(R u16 Z577 16),Z4492,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1409 u92 92),Z5531,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2223 43),(R Z7136 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u62 (R (R Z3182 u46 46) u54 54) 62)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z984,Z4936,Z984,Z984⟩,⟨Z1597,(R Z6570 u94 94),Z1597,Z1597⟩,⟨(R u113 Z2517 113),(R Z7479 u54 54),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3707,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1159,(R (R Z5099 u14 14) u78 78),Z1159,Z1159⟩,⟨(R u43 Z1802 43),(R Z6842 u92 92),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7704 u94 94),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4049 u14 14) u78 78),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1305,Z5238,Z1305,Z1305⟩,⟨(R Z2044 u111 111),(R Z6999 u92 92),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u43 Z3011 43),Z7818,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 Z660 109),Z4739,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1426,Z5653,Z1426,Z1426⟩,⟨(R u43 Z2245 43),Z7191,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3258 u111 111)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3540,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1016 88),Z4982,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1614,Z6717,Z1614,Z1614⟩,⟨(R u113 Z2553 113),(R Z7530 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3771,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u88 Z1178 88),(R (R Z5121 u14 14) u78 78),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1862,Z6863,Z1862,Z1862⟩,⟨Z2830,(R Z7745 u92 92),Z2830,Z2830⟩⟩,⟨⟨Z474,(R (R Z4138 u14 14) u78 78),Z474,Z474⟩,⟨Z1321,Z5327,Z1321,Z1321⟩,⟨Z2082,(R Z7023 u54 54),Z2082,Z2082⟩,⟨Z3070,(R Z7851 u54 54),Z3070,Z3070⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4767 u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1477,Z5978,Z1477,Z1477⟩,⟨(R u45 Z2306 45),(R Z7255 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3359,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z905,Z4825,Z905,Z905⟩,⟨(R u62 Z1528 62),(R Z6218 u54 54),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7419 u54 54),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z175,Z3608,Z175,Z175⟩,⟨Z1076,(R (R Z5060 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u16 Z1644 16),Z6780,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2628,Z7586,Z2628,Z2628⟩⟩,⟨⟨Z341,Z3861,Z341,Z341⟩,⟨(R u88 Z1235 88),(R (R Z5156 u14 14) u78 78),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1888,Z6910,Z1888,Z1888⟩,⟨(R u113 Z2921 113),(R (R Z7772 u54 54) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4186 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1381,Z5384,Z1381,Z1381⟩,⟨Z2202,Z7092,Z2202,Z2202⟩,(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R (R Z4908 u14 14) u78 78),Z936,Z936⟩,⟨Z1583,Z6438,Z1583,Z1583⟩,⟨(R u49 Z2505 49),(R Z7452 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z191,Z3656,Z191,Z191⟩,⟨(R u88 Z1122 88),(R (R Z5081 u14 14) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1772,Z6803,Z1772,Z1772⟩,⟨Z2681,Z7626,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z358 16),Z3883,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1278,Z5201,Z1278,Z1278⟩,⟨Z2017,(R Z6961 u92 92),Z2017,Z2017⟩,⟨Z2987,(R (R Z7791 u54 54) u94 94),Z2987,Z2987⟩⟩,⟨⟨Z606,Z4556,Z606,Z606⟩,⟨Z1414,Z5566,Z1414,Z1414⟩,⟨(R u107 Z2228 107),(R Z7148 u54 54),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3220⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,Z4942,Z989,Z989⟩,⟨Z1602,(R Z6590 u94 94),Z1602,Z1602⟩,⟨(R u113 Z2521 113),(R Z7484 u54 54),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3713,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1163,(R (R Z5104 u14 14) u78 78),Z1163,Z1163⟩,⟨(R u107 Z1819 107),(R Z6846 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7733 u92 92) u94 94),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u88 Z398 88),Z4076,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1309,Z5255,Z1309,Z1309⟩,⟨Z2049,(R Z7003 u94 94),Z2049,Z2049⟩,⟨(R u107 Z3033 107),(R Z7828 u54 54),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z724,(R (R Z4751 u14 14) u78 78),Z724,Z724⟩,⟨Z1430,Z5671,Z1430,Z1430⟩,⟨(R u43 Z2252 43),Z7200,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3557,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1022 88),Z4996,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1618,Z6725,Z1618,Z1618⟩,⟨(R u113 Z2557 113),(R Z7536 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z309,Z3794,Z309,Z309⟩,⟨(R u88 Z1182 88),(R (R Z5128 u14 14) u78 78),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1869,Z6872,Z1869,Z1869⟩,⟨(R Z2835 u120 120),(R (R Z7750 u54 54) u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z488,(R (R Z4146 u14 14) u78 78),Z488,Z488⟩,⟨Z1325,Z5339,Z1325,Z1325⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7030,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3076⟩,⟨⟨(R (R u16 (R Z800 u14 14) 16) u48 48),Z4775,(R (R u16 (R Z800 u14 14) 16) u48 48),(R (R u16 (R Z800 u14 14) 16) u48 48)⟩,⟨Z1503,Z6006,Z1503,Z1503⟩,⟨(R u45 Z2310 45),(R (R Z7261 u54 54) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3312 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z920,Z4838,Z920,Z920⟩,⟨(R Z1540 u14 14),(R Z6334 u54 54),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u112 Z2478 112),Z7437,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z179,Z3614,Z179,Z179⟩,⟨Z1083,(R (R Z5064 u14 14) u78 78),Z1083,Z1083⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6785,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u56 Z2647 56),(R Z7591 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z345,Z3866,Z345,Z345⟩,⟨(R u88 Z1244 88),(R (R Z5164 u14 14) u78 78),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u45 (R u38 Z1898 38) 45),Z6933,(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨Z2946,(R Z7776 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z551 107),Z4280,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1385,Z5416,Z1385,Z1385⟩,⟨Z2206,Z7104,Z2206,Z2206⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3470,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z959,(R (R Z4912 u14 14) u78 78),Z959,Z959⟩,⟨Z1587,(R Z6518 u54 54),Z1587,Z1587⟩,⟨(R u113 Z2509 113),(R (R Z7457 u54 54) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3675,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1128,(R (R Z5088 u14 14) u78 78),Z1128,Z1128⟩,⟨(R Z1780 u102 102),Z6812,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2713 113),(R (R Z7688 u92 92) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z366,Z3976,Z366,Z366⟩,⟨Z1284,Z5215,Z1284,Z1284⟩,⟨Z2026,(R Z6982 u92 92),Z2026,Z2026⟩,⟨(R Z2994 u126 126),(R Z7799 u54 54),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R Z615 u92 92),Z4588,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1418,Z5587,Z1418,Z1418⟩,⟨(R u107 Z2233 107),(R Z7159 u54 54),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3236⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z997,Z4949,Z997,Z997⟩,⟨Z1606,(R Z6614 u54 54),Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R Z7512 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3722,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1167,(R (R Z5109 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1837,(R Z6851 u94 94),Z1837,Z1837⟩,⟨(R u56 Z2791 56),(R (R (R Z7737 u54 54) u92 92) u94 94),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4122 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1313,Z5265,Z1313,Z1313⟩,⟨(R u56 Z2055 56),(R Z7008 u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u107 Z3042 107),(R Z7837 u54 54),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z761,(R (R Z4755 u14 14) u78 78),Z761,Z761⟩,⟨Z1434,Z5711,Z1434,Z1434⟩,⟨(R u107 Z2272 107),Z7225,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u62 Z3268 62)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,Z5012,Z1031,Z1031⟩,⟨Z1622,Z6733,Z1622,Z1622⟩,⟨(R u49 Z2588 49),Z7552,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z320,Z3823,Z320,Z320⟩,⟨Z1186,(R (R Z5135 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1875,Z6877,Z1875,Z1875⟩,⟨Z2839,(R Z7756 u92 92),Z2839,Z2839⟩⟩,⟨⟨Z500,(R (R Z4151 u14 14) u78 78),Z500,Z500⟩,⟨Z1342,Z5343,Z1342,Z1342⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7036,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3080⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4787,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1509,Z6050,Z1509,Z1509⟩,⟨(R u109 Z2315 109),Z7281,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z4867,Z926,Z926⟩,⟨Z1575,Z6406,Z1575,Z1575⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(R (R Z7444 u92 92) u94 94),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨Z183,Z3619,Z183,Z183⟩,⟨Z1093,(R (R Z5072 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6790,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2669,(R Z7595 u92 92),Z2669,Z2669⟩⟩,⟨⟨Z349,Z3875,Z349,Z349⟩,⟨(R (R u88 Z1252 88) u120 120),(R (R Z5180 u14 14) u78 78),(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨(R Z1939 u102 102),Z6940,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2962,(R Z7782 u94 94),Z2962,Z2962⟩⟩,⟨⟨(R u107 Z558 107),Z4396,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1400,Z5507,Z1400,Z1400⟩,⟨(R u43 Z2214 43),(R Z7130 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3153 u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,(R (R Z4920 u14 14) u78 78),Z971,Z971⟩,⟨Z1591,(R (R Z6553 u54 54) u92 92),Z1591,Z1591⟩,⟨(R u113 Z2513 113),Z7463,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3683,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1137 88),(R (R Z5092 u14 14) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u43 Z1789 43),Z6833,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2720 113),(R Z7696 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z3980 u14 14) u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1293,Z5225,Z1293,Z1293⟩,⟨Z2035,(R (R Z6992 u92 92) u94 94),Z2035,Z2035⟩,⟨(R Z2998 u126 126),Z7809,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4684,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1422,Z5611,Z1422,Z1422⟩,⟨(R u107 Z2240 107),(R Z7168 u54 54),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3524,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1004,Z4978,Z1004,Z1004⟩,⟨Z1610,(R Z6694 u54 54),Z1610,Z1610⟩,⟨(R u113 Z2549 113),(R Z7526 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3756,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1173 u24 24),(R (R Z5116 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1858,Z6857,Z1858,Z1858⟩,⟨(R u56 Z2797 56),(R Z7741 u92 92),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4130 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1317,Z5282,Z1317,Z1317⟩,⟨(R u38 Z2062 38),Z7017,(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨Z3052,(R Z7845 u54 54),Z3052,Z3052⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z4759 u14 14) u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1466,Z5773,Z1466,Z1466⟩,⟨(R u107 Z2276 107),Z7246,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u62 (R u56 Z3275 56) 62)⟩⟩,⟨⟨⟨Z158,Z3582,Z158,Z158⟩,⟨Z1044,Z5023,Z1044,Z1044⟩,⟨Z1626,Z6742,Z1626,Z1626⟩,⟨(R u113 Z2604 113),Z7558,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z328,Z3829,Z328,Z328⟩,⟨Z1193,(R (R Z5141 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1880,Z6888,Z1880,Z1880⟩,⟨(R u56 Z2857 56),(R Z7762 u92 92),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4155 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5353,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2175,Z7074,Z2175,Z2175⟩,(R Z3100 u92 92)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4798,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1515 u94 94),Z6074,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2323 109),(R Z7401 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z4815,Z894,Z894⟩,⟨Z1521,(R Z6194 u92 92),Z1521,Z1521⟩,⟨(R (R u109 Z2328 109) u111 111),Z7410,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z164,Z3599,Z164,Z164⟩,⟨Z1067,(R (R Z5057 u14 14) u78 78),Z1067,Z1067⟩,⟨(R u16 Z1637 16),Z6758,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2616 113),Z7565,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z335,Z3858,Z335,Z335⟩,⟨(R u88 Z1230 88),(R (R Z5150 u14 14) u78 78),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1885,Z6898,Z1885,Z1885⟩,⟨(R u56 (R Z2865 u24 24) 56),(R Z7769 u94 94),(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4168 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1362,Z5373,Z1362,Z1362⟩,⟨Z2196,Z7087,Z2196,Z2196⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,(R (R Z4905 u14 14) u78 78),Z932,Z932⟩,⟨Z1580,Z6426,Z1580,Z1580⟩,⟨(R u49 Z2495 49),(R (R Z7449 u54 54) u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z188,Z3652,Z188,Z188⟩,⟨Z1103,(R (R Z5077 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u38 Z1749 38),Z6800,(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨(R Z2677 u120 120),Z7618,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z354,Z3880,Z354,Z354⟩,⟨Z1267,Z5197,Z1267,Z1267⟩,⟨(R (R (R u38 Z1969 38) u46 46) u54 54),Z6954,(R (R (R u38 Z1969 38) u46 46) u54 54),(R (R (R u38 Z1969 38) u46 46) u54 54)⟩,⟨Z2976,(R (R Z7787 u54 54) u94 94),Z2976,Z2976⟩⟩,⟨⟨Z579,Z4512,Z579,Z579⟩,⟨(R Z1410 u92 92),Z5532,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2224 43),(R Z7139 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u62 (R (R Z3183 u46 46) u54 54) 62)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z985,Z4939,Z985,Z985⟩,⟨Z1599,(R Z6574 u94 94),Z1599,Z1599⟩,⟨(R u113 Z2518 113),Z7480,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1160,(R (R Z5101 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1807,(R Z6843 u92 92),Z1807,Z1807⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7708 u54 54),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4050 u14 14) u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1306,Z5244,Z1306,Z1306⟩,⟨(R Z2046 u111 111),(R Z7000 u92 92),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u43 Z3018 43),(R Z7819 u54 54),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z663 109),Z4741,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1427,Z5662,Z1427,Z1427⟩,⟨(R u43 Z2246 43),(R Z7192 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3260 u111 111)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3543,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1018,Z4988,Z1018,Z1018⟩,⟨Z1615,(R Z6721 u92 92),Z1615,Z1615⟩,⟨(R u113 Z2554 113),(R Z7532 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3773,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u88 Z1179 88),(R (R Z5124 u14 14) u78 78),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1863,Z6869,Z1863,Z1863⟩,⟨Z2831,(R Z7746 u92 92),Z2831,Z2831⟩⟩,⟨⟨Z475,(R (R Z4140 u14 14) u78 78),Z475,Z475⟩,⟨Z1322,Z5328,Z1322,Z1322⟩,⟨(R u112 Z2084 112),Z7024,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z3073,Z7852,Z3073,Z3073⟩⟩,⟨⟨(R u16 Z783 16),Z4768,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1481,(R Z5990 u92 92),Z1481,Z1481⟩,⟨(R u45 Z2307 45),(R Z7256 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3366,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z906,Z4829,Z906,Z906⟩,⟨(R u62 Z1532 62),Z6226,(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7422,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z176,Z3609,Z176,Z176⟩,⟨Z1077,(R (R Z5061 u14 14) u78 78),Z1077,Z1077⟩,⟨(R Z1647 u24 24),Z6782,(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u56 Z2639 56),Z7587,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z342,Z3862,Z342,Z342⟩,⟨(R u88 Z1238 88),(R (R Z5158 u14 14) u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1889,Z6911,Z1889,Z1889⟩,⟨(R u113 Z2928 113),(R Z7773 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4188 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1382,Z5387,Z1382,Z1382⟩,⟨Z2203,Z7094,Z2203,Z2203⟩,(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨⟨Z35,Z3464,Z35,Z35⟩,⟨Z941,(R (R Z4909 u14 14) u78 78),Z941,Z941⟩,⟨Z1584,Z6442,Z1584,Z1584⟩,⟨(R u113 Z2506 113),(R Z7453 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z192,Z3671,Z192,Z192⟩,⟨(R u88 Z1124 88),(R (R Z5082 u14 14) u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1773,Z6805,Z1773,Z1773⟩,⟨(R u49 Z2694 49),(R Z7627 u54 54),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z360,Z3884,Z360,Z360⟩,⟨Z1279,Z5202,Z1279,Z1279⟩,⟨Z2018,Z6965,Z2018,Z2018⟩,⟨Z2988,(R (R Z7792 u54 54) u94 94),Z2988,Z2988⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4563,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1415,Z5569,Z1415,Z1415⟩,⟨(R u107 Z2229 107),Z7149,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3232⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3503,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z991,Z4943,Z991,Z991⟩,⟨Z1603,(R Z6594 u94 94),Z1603,Z1603⟩,⟨Z2522,(R Z7485 u54 54),Z2522,Z2522⟩⟩,⟨⟨Z244,Z3716,Z244,Z244⟩,⟨Z1164,(R (R Z5105 u14 14) u78 78),Z1164,Z1164⟩,⟨(R u107 Z1827 107),(R Z6847 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z7734 u92 92) u94 94),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z401 u80 80),Z4084,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1310,Z5257,Z1310,Z1310⟩,⟨(R u38 Z2050 38),(R Z7004 u94 94),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R u107 Z3035 107),(R Z7829 u54 54),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u16 Z726 16),(R (R Z4752 u14 14) u78 78),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1431,Z5695,Z1431,Z1431⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z7206 u94 94),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3559,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,Z4999,Z1025,Z1025⟩,⟨Z1619,Z6726,Z1619,Z1619⟩,⟨(R u113 Z2558 113),(R Z7537 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z310,Z3795,Z310,Z310⟩,⟨(R u88 Z1183 88),(R (R Z5129 u14 14) u78 78),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1870,Z6873,Z1870,Z1870⟩,⟨(R Z2836 u120 120),(R Z7753 u92 92),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z489,(R (R Z4148 u14 14) u78 78),Z489,Z489⟩,⟨Z1326,Z5340,Z1326,Z1326⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7031 u54 54),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3077⟩,⟨⟨(R (R u16 (R Z801 u14 14) 16) u48 48),Z4781,(R (R u16 (R Z801 u14 14) 16) u48 48),(R (R u16 (R Z801 u14 14) 16) u48 48)⟩,⟨Z1504,Z6010,Z1504,Z1504⟩,⟨(R u45 Z2311 45),(R Z7263 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z923,Z4848,Z923,Z923⟩,⟨Z1572,Z6350,Z1572,Z1572⟩,⟨(R u112 (R Z2482 u111 111) 112),(R Z7440 u54 54),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨Z180,Z3615,Z180,Z180⟩,⟨Z1089,(R (R Z5066 u14 14) u78 78),Z1089,Z1089⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6787,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2648,(R Z7592 u92 92),Z2648,Z2648⟩⟩,⟨⟨Z346,Z3868,Z346,Z346⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R Z5172 u14 14) u78 78),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u45 (R u38 Z1899 38) 45),Z6935,(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨(R u62 Z2952 62),(R Z7777 u94 94),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u107 Z554 107),Z4304,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1397,Z5457,Z1397,Z1397⟩,⟨(R u43 Z2210 43),Z7120,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3471,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z960,(R (R Z4914 u14 14) u78 78),Z960,Z960⟩,⟨Z1588,(R (R Z6534 u92 92) u94 94),Z1588,Z1588⟩,⟨(R u113 Z2510 113),(R Z7458 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3677,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1131,(R (R Z5089 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1781,Z6813,Z1781,Z1781⟩,⟨(R u113 Z2714 113),(R Z7690 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z3977 u14 14) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1286,Z5221,Z1286,Z1286⟩,⟨Z2028,Z6987,Z2028,Z2028⟩,⟨(R Z2995 u126 126),(R Z7804 u54 54),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4600,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1419,Z5595,Z1419,Z1419⟩,⟨(R u107 Z2234 107),Z7160,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3519,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z998,Z4951,Z998,Z998⟩,⟨Z1607,(R Z6638 u54 54),Z1607,Z1607⟩,⟨(R u49 Z2530 49),(R (R Z7522 u92 92) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3733,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1168,(R (R Z5112 u14 14) u78 78),Z1168,Z1168⟩,⟨Z1850,(R (R Z6852 u54 54) u94 94),Z1850,Z1850⟩,⟨(R u56 Z2793 56),(R (R Z7738 u92 92) u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4124 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1314,Z5267,Z1314,Z1314⟩,⟨Z2056,Z7010,Z2056,Z2056⟩,⟨(R u107 Z3044 107),(R Z7839 u54 54),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z764,(R (R Z4756 u14 14) u78 78),Z764,Z764⟩,⟨Z1435,Z5714,Z1435,Z1435⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z7238 u92 92),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,(R u56 Z3269 56)⟩⟩,⟨⟨⟨Z139,Z3578,Z139,Z139⟩,⟨(R u88 Z1034 88),Z5014,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1623,(R Z6738 u92 92),Z1623,Z1623⟩,⟨(R u49 Z2591 49),(R Z7553 u54 54),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z321,Z3826,Z321,Z321⟩,⟨Z1187,(R (R Z5137 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1876,(R Z6878 u54 54),Z1876,Z1876⟩,⟨(R u56 Z2845 56),(R Z7757 u92 92),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z501,(R (R Z4152 u14 14) u78 78),Z501,Z501⟩,⟨Z1343,Z5349,Z1343,Z1343⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7047,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3083⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4789,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1510,Z6058,Z1510,Z1510⟩,⟨(R u109 Z2316 109),(R Z7289 u54 54),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,Z4869,Z927,Z927⟩,⟨Z1576,(R Z6410 u92 92),Z1576,Z1576⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R Z7445 u92 92),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z184,Z3620,Z184,Z184⟩,⟨Z1094,(R (R Z5073 u14 14) u78 78),Z1094,Z1094⟩,⟨Z1731,Z6792,Z1731,Z1731⟩,⟨Z2670,(R Z7597 u94 94),Z2670,Z2670⟩⟩,⟨⟨Z350,Z3876,Z350,Z350⟩,⟨(R (R u88 Z1253 88) u120 120),(R (R Z5182 u14 14) u78 78),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨(R u38 Z1950 38),Z6941,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u62 Z2963 62),(R (R Z7783 u54 54) u94 94),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z559,Z4420,Z559,Z559⟩,⟨Z1401,Z5511,Z1401,Z1401⟩,⟨(R u43 Z2216 43),(R Z7132 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u62 Z3171 62)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z979,Z4921,Z979,Z979⟩,⟨Z1592,(R (R Z6554 u54 54) u92 92),Z1592,Z1592⟩,⟨(R u113 Z2514 113),Z7474,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1140,(R (R Z5093 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u43 Z1792 43),(R (R Z6839 u92 92) u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2725 113),(R Z7697 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z383,Z4016,Z383,Z383⟩,⟨Z1301,Z5228,Z1301,Z1301⟩,⟨Z2038,(R Z6996 u92 92),Z2038,Z2038⟩,⟨Z2999,(R Z7812 u54 54),Z2999,Z2999⟩⟩,⟨⟨(R u45 Z638 45),Z4692,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1423,Z5614,Z1423,Z1423⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7169 u54 54),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3527,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,Z4979,Z1005,Z1005⟩,⟨Z1611,(R Z6698 u54 54),Z1611,Z1611⟩,⟨(R u113 Z2550 113),(R (R Z7527 u54 54) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3763,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u88 Z1175 88),(R (R Z5117 u14 14) u78 78),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1859,Z6858,Z1859,Z1859⟩,⟨Z2807,(R Z7742 u92 92),Z2807,Z2807⟩⟩,⟨⟨Z455,(R (R Z4132 u14 14) u78 78),Z455,Z455⟩,⟨Z1318,Z5295,Z1318,Z1318⟩,⟨(R u56 (R u38 Z2065 38) 56),(R Z7018 u54 54),(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,⟨Z3063,Z7848,Z3063,Z3063⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z4761 u14 14) u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1467,Z5776,Z1467,Z1467⟩,⟨(R u107 Z2277 107),Z7247,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u62 Z3277 62)⟩⟩,⟨⟨⟨Z159,Z3585,Z159,Z159⟩,⟨Z1051,Z5026,Z1051,Z1051⟩,⟨(R u16 Z1628 16),(R Z6744 u54 54),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2605 113),Z7560,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z330,Z3830,Z330,Z330⟩,⟨Z1194,(R (R Z5142 u14 14) u78 78),Z1194,Z1194⟩,⟨Z1881,(R Z6892 u94 94),Z1881,Z1881⟩,⟨(R u56 (R Z2861 u54 54) 56),(R (R Z7763 u54 54) u92 92),(R u56 (R Z2861 u54 54) 56),(R u56 (R Z2861 u54 54) 56)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4156 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5357,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R Z2176 u46 46),Z7076,(R Z2176 u46 46),(R Z2176 u46 46)⟩,(R Z3101 u92 92)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4801,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1516 u94 94),Z6082,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2324 109),(R Z7402 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3355,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z898,Z4816,Z898,Z898⟩,⟨(R u62 Z1523 62),(R Z6198 u94 94),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u112 (R u109 Z2356 109) 112),(R Z7413 u92 92),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨Z165,Z3601,Z165,Z165⟩,⟨Z1068,(R (R Z5058 u14 14) u78 78),Z1068,Z1068⟩,⟨Z1638,(R Z6760 u54 54),Z1638,Z1638⟩,⟨(R u113 Z2617 113),(R Z7578 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z336,Z3859,Z336,Z336⟩,⟨(R u88 Z1232 88),(R (R Z5151 u14 14) u78 78),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1886,Z6900,Z1886,Z1886⟩,⟨(R u56 (R (R Z2866 u24 24) u54 54) 56),(R Z7770 u94 94),(R u56 (R (R Z2866 u24 24) u54 54) 56),(R u56 (R (R Z2866 u24 24) u54 54) 56)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4178 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1365,Z5375,Z1365,Z1365⟩,⟨Z2199,Z7089,Z2199,Z2199⟩,(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,(R (R Z4906 u14 14) u78 78),Z933,Z933⟩,⟨Z1581,Z6430,Z1581,Z1581⟩,⟨(R u49 Z2496 49),(R Z7450 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z189,Z3653,Z189,Z189⟩,⟨Z1112,(R (R Z5078 u14 14) u78 78),Z1112,Z1112⟩,⟨Z1755,Z6801,Z1755,Z1755⟩,⟨(R Z2679 u120 120),(R Z7619 u54 54),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u16 Z355 16),Z3881,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1275,Z5198,Z1275,Z1275⟩,⟨Z1996,(R Z6955 u54 54),Z1996,Z1996⟩,⟨Z2982,(R Z7789 u94 94),Z2982,Z2982⟩⟩,⟨⟨(R u16 Z582 16),Z4516,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1411 u92 92),Z5544,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2225 43),(R (R Z7141 u54 54) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u62 (R (R Z3184 u46 46) u54 54) 62)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,Z4940,Z986,Z986⟩,⟨Z1600,(R Z6582 u94 94),Z1600,Z1600⟩,⟨(R u113 Z2519 113),Z7482,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1161,(R (R Z5102 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u107 Z1815 107),(R (R Z6844 u54 54) u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2783 u102 102) u120 120),Z7711,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z392,(R (R Z4051 u14 14) u78 78),Z392,Z392⟩,⟨Z1307,Z5247,Z1307,Z1307⟩,⟨(R Z2047 u111 111),(R Z7001 u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u107 Z3028 107),(R Z7823 u54 54),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z664 109),Z4745,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1428,Z5665,Z1428,Z1428⟩,⟨(R u43 Z2250 43),(R Z7193 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3261 u111 111)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1019,Z4992,Z1019,Z1019⟩,⟨Z1616,(R Z6722 u94 94),Z1616,Z1616⟩,⟨(R u113 Z2555 113),(R Z7534 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3774,Z300,Z300⟩,⟨(R u88 Z1180 88),(R (R Z5126 u14 14) u78 78),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1864,(R Z6870 u54 54),Z1864,Z1864⟩,⟨Z2833,(R Z7748 u92 92),Z2833,Z2833⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4142 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1323,Z5329,Z1323,Z1323⟩,⟨(R u112 Z2093 112),(R Z7027 u54 54),(R u112 Z2093 112),(R u112 Z2093 112)⟩,Z3074⟩,⟨⟨(R u16 Z785 16),Z4770,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1489,(R Z5994 u94 94),Z1489,Z1489⟩,⟨(R u45 Z2308 45),(R Z7257 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u112 Z3300 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z907,Z4835,Z907,Z907⟩,⟨(R u62 Z1534 62),Z6298,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u112 Z2472 112),(R Z7434 u92 92),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z177,Z3610,Z177,Z177⟩,⟨Z1078,(R (R Z5062 u14 14) u78 78),Z1078,Z1078⟩,⟨(R u88 Z1660 88),(R Z6783 u92 92),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u56 Z2645 56),(R (R Z7588 u92 92) u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z343,Z3863,Z343,Z343⟩,⟨(R u88 Z1239 88),(R (R Z5159 u14 14) u78 78),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1890,Z6912,Z1890,Z1890⟩,⟨(R u113 Z2937 113),(R Z7774 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4215,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1383,Z5400,Z1383,Z1383⟩,⟨Z2204,Z7101,Z2204,Z2204⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z957,(R (R Z4910 u14 14) u78 78),Z957,Z957⟩,⟨Z1585,Z6446,Z1585,Z1585⟩,⟨(R u113 Z2507 113),(R Z7455 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z193,Z3672,Z193,Z193⟩,⟨(R u88 Z1125 88),(R (R Z5085 u14 14) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1778 u102 102),(R Z6808 u92 92),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2708 113),(R Z7628 u54 54),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3885,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1281,Z5205,Z1281,Z1281⟩,⟨Z2020,Z6966,Z2020,Z2020⟩,⟨Z2992,(R (R Z7793 u54 54) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R Z613 u80 80),Z4568,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1416,Z5574,Z1416,Z1416⟩,⟨(R u107 Z2230 107),Z7151,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z992,Z4945,Z992,Z992⟩,⟨Z1604,(R Z6597 u94 94),Z1604,Z1604⟩,⟨(R u49 Z2524 49),Z7496,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3718,Z247,Z247⟩,⟨Z1165,(R (R Z5106 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u107 Z1828 107),(R Z6848 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2787,(R (R Z7735 u92 92) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z406,Z4088,Z406,Z406⟩,⟨Z1311,Z5258,Z1311,Z1311⟩,⟨(R u56 (R u38 Z2052 38) 56),(R (R Z7005 u54 54) u94 94),(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,⟨(R u107 Z3037 107),(R Z7833 u54 54),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4753 u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1432,Z5708,Z1432,Z1432⟩,⟨(R u107 Z2270 107),Z7216,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u62 Z3265 62)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1027 88),Z5003,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1620,(R Z6727 u54 54),Z1620,Z1620⟩,⟨(R u49 Z2576 49),(R Z7538 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z315,Z3799,Z315,Z315⟩,⟨(R u88 Z1184 88),(R (R Z5131 u14 14) u78 78),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1873,(R Z6874 u54 54),Z1873,Z1873⟩,⟨(R Z2837 u120 120),(R Z7754 u92 92),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z495,(R (R Z4149 u14 14) u78 78),Z495,Z495⟩,⟨Z1327,Z5341,Z1327,Z1327⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7032 u54 54),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3078⟩,⟨⟨(R (R u16 Z802 16) u48 48),Z4783,(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨Z1506,(R Z6014 u54 54),Z1506,Z1506⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z7264 u94 94),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,Z4859,Z924,Z924⟩,⟨Z1573,(R Z6366 u94 94),Z1573,Z1573⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),Z7442,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z181,Z3616,Z181,Z181⟩,⟨Z1090,(R (R Z5067 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6788,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2652,(R (R Z7593 u54 54) u92 92),Z2652,Z2652⟩⟩,⟨⟨Z347,Z3873,Z347,Z347⟩,⟨(R (R u88 Z1250 88) u120 120),(R (R Z5175 u14 14) u78 78),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨(R u109 Z1930 109),(R Z6936 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u62 Z2958 62),(R (R Z7778 u54 54) u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u107 Z556 107),Z4383,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1398,Z5463,Z1398,Z1398⟩,⟨(R u43 Z2212 43),(R (R Z7128 u92 92) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3472,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z962,(R (R Z4915 u14 14) u78 78),Z962,Z962⟩,⟨Z1589,(R Z6538 u92 92),Z1589,Z1589⟩,⟨(R u113 Z2511 113),(R Z7459 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3680,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1133 88),(R (R Z5090 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1782 u102 102),(R Z6814 u54 54),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2718 113),(R (R Z7693 u54 54) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z3978 u14 14) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1287,Z5223,Z1287,Z1287⟩,⟨Z2029,(R Z6988 u54 54),Z2029,Z2029⟩,⟨Z2996,Z7806,Z2996,Z2996⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4612,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1420,Z5608,Z1420,Z1420⟩,⟨(R u107 Z2238 107),(R Z7163 u54 54),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3238⟩⟩,⟨⟨⟨Z87,Z3521,Z87,Z87⟩,⟨Z999,Z4969,Z999,Z999⟩,⟨Z1608,(R Z6658 u54 54),Z1608,Z1608⟩,⟨(R u49 Z2531 49),(R Z7523 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z276,Z3735,Z276,Z276⟩,⟨(R Z1170 u24 24),(R (R Z5114 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1853,(R Z6853 u94 94),Z1853,Z1853⟩,⟨(R u56 Z2795 56),(R (R Z7739 u92 92) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4126 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,Z5270,Z1315,Z1315⟩,⟨(R u56 Z2059 56),Z7011,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u107 Z3045 107),(R Z7843 u54 54),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z767,(R (R Z4757 u14 14) u78 78),Z767,Z767⟩,⟨Z1437,Z5716,Z1437,Z1437⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z7239 u94 94),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,Z3271⟩⟩,⟨⟨⟨Z141,Z3579,Z141,Z141⟩,⟨(R Z1039 u92 92),Z5018,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1624,(R Z6739 u94 94),Z1624,Z1624⟩,⟨(R u113 Z2602 113),Z7556,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z323,Z3827,Z323,Z323⟩,⟨Z1188,(R (R Z5138 u14 14) u78 78),Z1188,Z1188⟩,⟨Z1877,(R Z6879 u54 54),Z1877,Z1877⟩,⟨(R u56 Z2846 56),(R Z7758 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z505,(R (R Z4153 u14 14) u78 78),Z505,Z505⟩,⟨Z1353,Z5351,Z1353,Z1353⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7071,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3089⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4792,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1513 u94 94),(R Z6062 u92 92),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2317 109),Z7292,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3412,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,Z4870,Z929,Z929⟩,⟨Z1577,(R Z6414 u94 94),Z1577,Z1577⟩,⟨(R u49 Z2490 49),(R Z7446 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z185,Z3632,Z185,Z185⟩,⟨Z1095,(R (R Z5074 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u38 Z1742 38),Z6793,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨Z2674,(R (R Z7601 u54 54) u94 94),Z2674,Z2674⟩⟩,⟨⟨Z351,Z3877,Z351,Z351⟩,⟨Z1254,(R (R Z5191 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u38 Z1956 38),(R Z6942 u54 54),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u62 Z2965 62),(R Z7784 u94 94),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z565,Z4476,Z565,Z565⟩,⟨(R Z1407 u92 92),Z5518,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2217 43),(R (R Z7133 u54 54) u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u62 (R (R Z3179 u46 46) u54 54) 62)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,Z4925,Z980,Z980⟩,⟨Z1593,(R Z6562 u92 92),Z1593,Z1593⟩,⟨(R u113 Z2515 113),(R Z7475 u54 54),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1146 u94 94),(R (R Z5095 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u43 Z1793 43),(R Z6840 u92 92),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2726 113),(R (R Z7701 u54 54) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4040,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1302,Z5232,Z1302,Z1302⟩,⟨Z2041,(R (R Z6997 u54 54) u92 92),Z2041,Z2041⟩,⟨(R u43 Z3005 43),Z7816,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4733 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1424,Z5622,Z1424,Z1424⟩,⟨Z2242,Z7170,Z2242,Z2242⟩,Z3250⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3528,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1009,Z4980,Z1009,Z1009⟩,⟨Z1612,Z6714,Z1612,Z1612⟩,⟨(R u113 Z2551 113),(R Z7528 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3765,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u88 Z1176 88),(R (R Z5118 u14 14) u78 78),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1860,(R Z6859 u54 54),Z1860,Z1860⟩,⟨Z2827,(R Z7743 u92 92),Z2827,Z2827⟩⟩,⟨⟨Z459,(R (R Z4133 u14 14) u78 78),Z459,Z459⟩,⟨Z1319,Z5300,Z1319,Z1319⟩,⟨(R u56 Z2068 56),Z7019,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3065,(R Z7849 u54 54),Z3065,Z3065⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z4762 u14 14) u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1468,Z5804,Z1468,Z1468⟩,⟨(R u107 Z2278 107),(R (R Z7248 u92 92) u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u62 (R u56 Z3279 56) 62)⟩⟩,⟨⟨⟨Z160,Z3589,Z160,Z160⟩,⟨Z1063,Z5036,Z1063,Z1063⟩,⟨Z1629,Z6751,Z1629,Z1629⟩,⟨(R u113 Z2612 113),(R Z7561 u54 54),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z331,Z3831,Z331,Z331⟩,⟨Z1200,(R (R Z5145 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1882,Z6893,Z1882,Z1882⟩,⟨(R u56 (R (R Z2862 u24 24) u54 54) 56),(R (R Z7764 u54 54) u92 92),(R u56 (R (R Z2862 u24 24) u54 54) 56),(R u56 (R (R Z2862 u24 24) u54 54) 56)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4162 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5360,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R Z2177 u46 46),Z7077,(R Z2177 u46 46),(R Z2177 u46 46)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4806,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1517 u94 94),(R Z6086 u54 54),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2325 109),Z7405,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3337⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35556 ok35556)
