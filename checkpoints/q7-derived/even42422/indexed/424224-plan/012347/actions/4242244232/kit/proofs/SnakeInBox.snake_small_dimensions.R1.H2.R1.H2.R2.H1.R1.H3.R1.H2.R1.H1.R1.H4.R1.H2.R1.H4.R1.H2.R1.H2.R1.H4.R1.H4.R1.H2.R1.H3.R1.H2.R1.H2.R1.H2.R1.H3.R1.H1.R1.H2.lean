import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s24557 : Store4 := (node (node (node (node (node (node (lf 5639) (lf 206149) (lf 5639) (lf 5639)) (node (lf 42286737) (lf 66672684) (lf 42286737) (lf 42286737)) (node (lf 8202774059) (lf 16799283079276) (lf 8202774059) (lf 8202774059)) (node (lf 59095757) (lf 8389845516341284) (lf 59095757) (lf 59095757))) (node (node (lf 27017945737) (lf 51210292) (lf 27017945737) (lf 27017945737)) (node (lf 44387977) (lf 14519709476872) (lf 44387977) (lf 44387977)) (node (lf 8036632797480068) (lf 15964430192652) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64869095) (lf 15968178830396) (lf 64869095) (lf 64869095))) (node (node (lf 7259957204161670) (lf 58794000) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 25412586125) (lf 15972888006676) (lf 25412586125) (lf 25412586125)) (node (lf 8317833031813260) (lf 21513665556) (lf 8317833031813260) (lf 8317833031813260)) (lf 29151793)) (node (node (lf 8139287) (lf 30113559580) (lf 8139287) (lf 8139287)) (node (lf 12186746441872) (lf 14523744937002) (lf 12186746441872) (lf 12186746441872)) (node (lf 45651) (lf 14317315465264) (lf 45651) (lf 45651)) (lf 206089))) (node (node (node (lf 6836920372497540) (lf 210263) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 7125357093) (lf 24474840116) (lf 7125357093) (lf 7125357093)) (node (lf 96829) (lf 21510519816) (lf 96829) (lf 96829)) (node (lf 58981) (lf 8597928361883686) (lf 58981) (lf 58981))) (node (node (lf 53287563) (lf 6414020422152208) (lf 53287563) (lf 53287563)) (node (lf 5372024291182269986) (lf 15971274248200) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 31327621831) (lf 6626363069977612) (lf 31327621831) (lf 31327621831)) (node (lf 31332602024) (lf 8601235755161704) (lf 31332602024) (lf 31332602024))) (node (node (lf 9575653213215756) (lf 17477335535640) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 6589009423) (lf 41985598) (lf 6589009423) (lf 6589009423)) (node (lf 8389164252632206) (lf 8596688995374100) (lf 8389164252632206) (lf 8389164252632206)) (lf 64875251)) (node (node (lf 9857674860046344) (lf 24469072926) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8201201173) (lf 29976722480) (lf 8201201173) (lf 8201201173)) (node (lf 114375) (lf 27959271486) (lf 114375) (lf 114375)) (lf 215325))) (node (node (node (lf 43330181) (lf 213919) (lf 43330181) (lf 43330181)) (node (lf 7394316839) (lf 27696602166) (lf 7394316839) (lf 7394316839)) (node (lf 25416001708) (lf 6626774849970184) (lf 25416001708) (lf 25416001708)) (node (lf 118435) (lf 8316453919946794) (lf 118435) (lf 118435))) (node (node (lf 27552717451) (lf 6414432739015696) (lf 27552717451) (lf 27552717451)) (node (lf 6588487205) (lf 14521858541582) (lf 6588487205) (lf 6588487205)) (node (lf 54368971) (lf 8386818638116876) (lf 54368971) (lf 54368971)) (lf 8812479994762410)) (node (node (lf 28093784717) (lf 17481630519320) (lf 28093784717) (lf 28093784717)) (node (lf 23802500751) (lf 29973576740) (lf 23802500751) (lf 23802500751)) (node (lf 30253883081) (lf 8390118246766612) (lf 30253883081) (lf 30253883081)) (lf 126583)) (node (node (lf 8141339) (lf 17479218785320) (lf 8141339) (lf 8141339)) (node (lf 32930883237) (lf 29979868220) (lf 32930883237) (lf 32930883237)) (node (lf 56988313) (lf 6274247689784356) (lf 56988313) (lf 56988313)) (lf 200999))) (node (node (node (lf 6977933276680327) (lf 83484) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 5513169417) (lf 58822728) (lf 5513169417) (lf 5513169417)) (node (lf 5840188786643076100) (lf 5991120222297100) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 26511909) (lf 8597929704060976) (lf 26511909) (lf 26511909))) (node (node (lf 10615537167) (lf 24196966416) (lf 10615537167) (lf 10615537167)) (node (lf 8199096845) (lf 16383592684558) (lf 8199096845) (lf 8199096845)) (node (lf 31864494795) (lf 6626363338413070) (lf 31864494795) (lf 31864494795)) (lf 34288293551)) (node (node (lf 76309) (lf 34135363612) (lf 76309) (lf 76309)) (node (lf 12869165) (lf 14525086070822) (lf 12869165) (lf 12869165)) (node (lf 124627) (lf 14315973287974) (lf 124627) (lf 124627)) (lf 55869)) (node (node (lf 81439) (lf 23398997036) (lf 81439) (lf 81439)) (node (lf 48064167) (lf 32804497470) (lf 48064167) (lf 48064167)) (node (lf 114331) (lf 7330466055086116) (lf 114331) (lf 114331)) (lf 205107)))) (node (node (node (node (lf 71301) (lf 211277) (lf 71301) (lf 71301)) (node (lf 59064985) (lf 17479220358190) (lf 59064985) (lf 59064985)) (node (lf 5660817756472759322) (lf 5850244757067784) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 48671) (lf 6626366559638566) (lf 48671) (lf 48671))) (node (node (lf 7048438653193348) (lf 51211318) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 23800924809) (lf 15346490689544) (lf 23800924809) (lf 23800924809)) (node (lf 52792967) (lf 5992632050796556) (lf 52792967) (lf 52792967)) (node (lf 62770887) (lf 8317006091683900) (lf 62770887) (lf 62770887))) (node (node (lf 74257) (lf 5921852599843864) (lf 74257) (lf 74257)) (node (lf 6626779844921484) (lf 16795911120916) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 106063) (lf 16789066016788) (lf 106063) (lf 106063)) (lf 55913)) (node (node (lf 41759383) (lf 54041628) (lf 41759383) (lf 41759383)) (node (lf 5516420955310679586) (lf 29975149610) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 45591) (lf 16791216646192) (lf 45591) (lf 45591)) (lf 211217))) (node (node (node (lf 9705989) (lf 218459) (lf 9705989) (lf 9705989)) (node (lf 5263726381305709572) (lf 7473129837336628) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8202770973) (lf 5851894024521736) (lf 8202770973) (lf 8202770973)) (node (lf 58987) (lf 8600952018882598) (lf 58987) (lf 58987))) (node (node (lf 44906123) (lf 7469551592681488) (lf 44906123) (lf 44906123)) (node (lf 23533541003) (lf 16383591111688) (lf 23533541003) (lf 23533541003)) (node (lf 31329723081) (lf 8596687921632268) (lf 31329723081) (lf 31329723081)) (lf 29152811)) (node (node (lf 21647138445) (lf 6345164579691544) (lf 21647138445) (lf 21647138445)) (node (lf 14911036943) (lf 31733923948) (lf 14911036943) (lf 14911036943)) (node (lf 10892384841) (lf 8174888844025876) (lf 10892384841) (lf 10892384841)) (lf 64874163)) (node (node (lf 21649239689) (lf 27421874206) (lf 21649239689) (lf 21649239689)) (node (lf 15717393941) (lf 16385212210224) (lf 15717393941) (lf 15717393941)) (node (lf 102039) (lf 32791128126) (lf 102039) (lf 102039)) (lf 210207))) (node (node (node (lf 69127) (lf 211867) (lf 69127) (lf 69127)) (node (lf 24607806119) (lf 26892341306) (lf 24607806119) (lf 24607806119)) (node (lf 8470158879) (lf 12937531521032) (lf 8470158879) (lf 8470158879)) (node (lf 124611) (lf 8319477576945706) (lf 124611) (lf 124611))) (node (node (lf 27560059533) (lf 6133644954980368) (lf 27560059533) (lf 27560059533)) (node (lf 8199099941) (lf 14522663851022) (lf 8199099941) (lf 8199099941)) (node (lf 105037) (lf 8319473550413836) (lf 105037) (lf 105037)) (lf 28613165)) (node (node (lf 28097979017) (lf 28494047256) (lf 28097979017) (lf 28097979017)) (node (lf 32124526223) (lf 15972892200996) (lf 32124526223) (lf 32124526223)) (node (lf 28105347729) (lf 12116681580580) (lf 28105347729) (lf 28105347729)) (lf 64868023)) (node (node (lf 41760395) (lf 26887622696) (lf 41760395) (lf 41760395)) (node (lf 47532693) (lf 16246165788732) (lf 47532693) (lf 47532693)) (node (lf 47643) (lf 8596416264948772) (lf 47643) (lf 47643)) (lf 199979))) (node (node (node (lf 5509489161) (lf 12528863702046) (lf 5509489161) (lf 5509489161)) (node (lf 14103629321) (lf 58824780) (lf 14103629321) (lf 14103629321)) (node (lf 30789702341) (lf 5991532539160588) (lf 30789702341) (lf 30789702341)) (node (lf 61196965) (lf 8319478382252080) (lf 61196965) (lf 61196965))) (node (node (lf 21378702983) (lf 7049675586696208) (lf 21378702983) (lf 21378702983)) (node (lf 23801976485) (lf 29972572180) (lf 23801976485) (lf 23801976485)) (node (lf 31863445133) (lf 6909075267811342) (lf 31863445133) (lf 31863445133)) (lf 17486886587598)) (node (node (lf 11422413333) (lf 45111324) (lf 11422413333) (lf 11422413333)) (node (lf 6588486161) (lf 14526159816742) (lf 6588486161) (lf 6588486161)) (node (lf 15725791765) (lf 12254925841450) (lf 15725791765) (lf 15725791765)) (lf 17557085609182)) (node (node (lf 10069198377856014) (lf 25009615916) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 16929599868054) (lf 16247778498628) (lf 16929599868054) (lf 16929599868054)) (node (lf 128715) (lf 6626916047021092) (lf 128715) (lf 128715)) (lf 210235)))) (node (node (node (node (lf 71303) (lf 215375) (lf 71303) (lf 71303)) (node (lf 20003) (lf 26889195566) (lf 20003) (lf 20003)) (node (lf 25145726619) (lf 11014210853896) (lf 25145726619) (lf 25145726619)) (node (lf 114335) (lf 8174891259944998) (lf 114335) (lf 114335))) (node (node (lf 71179) (lf 53577292) (lf 71179) (lf 71179)) (node (lf 31317117577) (lf 15347295998984) (lf 31317117577) (lf 31317117577)) (node (lf 10890808841) (lf 8174063136557068) (lf 10890808841) (lf 10890808841)) (node (lf 8671741968485542) (lf 8599305704218684) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 6581132809) (lf 15414409051160) (lf 6581132809) (lf 6581132809)) (node (lf 8316454338906252) (lf 29974151206) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 6020685853485732878) (lf 6274108103346196) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 55857)) (node (node (lf 48049811) (lf 130076) (lf 48049811) (lf 48049811)) (node (lf 25146254995) (lf 15972893773866) (lf 25146254995) (lf 25146254995)) (node (lf 111315) (lf 16791485081650) (lf 111315) (lf 111315)) (lf 210195))) (node (node (node (lf 18106885) (lf 207203) (lf 18106885) (lf 18106885)) (node (lf 24338844293) (lf 58812468) (lf 24338844293) (lf 24338844293)) (node (lf 16017965) (lf 8314800089090056) (lf 16017965) (lf 16017965)) (node (lf 118501) (lf 7330466860392490) (lf 118501) (lf 118501))) (node (node (lf 6047408653) (lf 11976528377872) (lf 6047408653) (lf 6047408653)) (node (lf 25144678027) (lf 15346760174604) (lf 25144678027) (lf 25144678027)) (node (lf 8177645701663940) (lf 8174887770284044) (lf 8177645701663940) (lf 8177645701663940)) (lf 65919723)) (node (node (lf 23794622089) (lf 24199063576) (lf 23794622089) (lf 23794622089)) (node (lf 8468059663) (lf 14522669618212) (lf 8468059663) (lf 8468059663)) (node (lf 10892382737) (lf 12251947361300) (lf 10892382737) (lf 10892382737)) (lf 30722613)) (node (node (lf 42283669) (lf 58801182) (lf 42283669) (lf 42283669)) (node (lf 15717386773) (lf 29977246770) (lf 15717386773) (lf 15717386773)) (node (lf 23374409) (lf 16245755795536) (lf 23374409) (lf 23374409)) (lf 220447))) (node (node (node (lf 37556871) (lf 51191824) (lf 37556871) (lf 37556871)) (node (lf 31050256007) (lf 58815546) (lf 31050256007) (lf 31050256007)) (node (lf 90785) (lf 8386818101245960) (lf 90785) (lf 90785)) (node (lf 117349) (lf 8315767530480688) (lf 117349) (lf 117349))) (node (node (lf 7189451020506244) (lf 17477333438480) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 14645746219) (lf 14525079779342) (lf 14645746219) (lf 14645746219)) (node (lf 14651005453) (lf 12116139991054) (lf 14651005453) (lf 14651005453)) (lf 31871060172)) (node (node (lf 7330465535301768) (lf 12803044293660) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 32123997839) (lf 16385209064484) (lf 32123997839) (lf 32123997839)) (node (lf 14390073069712) (lf 13491071125540) (lf 14390073069712) (lf 14390073069712)) (lf 66975475)) (node (node (lf 12803069781130) (lf 27424495656) (lf 12803069781130) (lf 12803069781130)) (node (lf 32932981413) (lf 16795921606716) (lf 32932981413) (lf 32932981413)) (node (lf 6237280849675981850) (lf 7330053738222628) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 216367))) (node (node (node (lf 4757210232804084740) (lf 12392902453294) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14105727497) (lf 58825806) (lf 14105727497) (lf 14105727497)) (node (lf 30791801541) (lf 8595176093132812) (lf 30791801541) (lf 30791801541)) (node (lf 64342725) (lf 8601228238968880) (lf 64342725) (lf 64342725))) (node (node (lf 27824824975) (lf 7191375148781584) (lf 27824824975) (lf 27824824975)) (node (lf 23264578189) (lf 14522665423892) (lf 23264578189) (lf 23264578189)) (node (lf 29717011085) (lf 8386818906552334) (lf 29717011085) (lf 29717011085)) (lf 17486885526702)) (node (node (lf 28628560517) (lf 34136939548) (lf 28628560517) (lf 28628560517)) (node (lf 10699422554935312) (lf 16246160021542) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 32940337813) (lf 14316510158890) (lf 32940337813) (lf 32940337813)) (lf 17557085609182)) (node (node (lf 21381328527) (lf 7262022529488940) (lf 21381328527) (lf 21381328527)) (node (lf 93849) (lf 16385220598864) (lf 93849) (lf 93849)) (node (lf 113245) (lf 12941289617444) (lf 113245) (lf 113245)) (lf 198973)))) (node (node (node (node (lf 83595) (lf 212309) (lf 83595) (lf 83595)) (node (lf 85667) (lf 17482441595950) (lf 85667) (lf 85667)) (node (lf 17205151229082) (lf 11291504691208) (lf 17205151229082) (lf 17205151229082)) (node (lf 15491736383648) (lf 7331290957248550) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 19682827) (lf 114851) (lf 19682827) (lf 19682827)) (node (lf 8174891678910600) (lf 14525078206472) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 14114132489) (lf 6203875723856908) (lf 14114132489) (lf 14114132489)) (node (lf 31333140648) (lf 8390123615475772) (lf 31333140648) (lf 31333140648))) (node (node (lf 10876099081) (lf 6555858496933912) (lf 10876099081) (lf 10876099081)) (node (lf 8468586027) (lf 28366684210) (lf 8468586027) (lf 8468586027)) (node (lf 32132404879) (lf 8596276678510612) (lf 32132404879) (lf 32132404879)) (lf 27566641)) (node (node (lf 78361) (lf 23126890526) (lf 78361) (lf 78361)) (node (lf 8527424074368146) (lf 16795916888106) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 111255) (lf 15968193531964) (lf 111255) (lf 111255)) (lf 214297))) (node (node (node (lf 51712645) (lf 215971) (lf 51712645) (lf 51712645)) (node (lf 8034429471640226) (lf 26891292726) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 49641141) (lf 8174200038640648) (lf 49641141) (lf 49641141)) (node (lf 117411) (lf 8315766725174314) (lf 117411) (lf 117411))) (node (node (lf 4829408839209325572) (lf 14175560022032) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 8245123388097674) (lf 15972885909516) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8177645701663880) (lf 6909074999375884) (lf 8177645701663880) (lf 8177645701663880)) (lf 62772939)) (node (node (lf 21647137417) (lf 25004373016) (lf 21647137417) (lf 21647137417)) (node (lf 14914706983) (lf 14523743364132) (lf 14914706983) (lf 14914706983)) (node (lf 21271057) (lf 16787446987796) (lf 21271057) (lf 21271057)) (lf 32946899124)) (node (node (lf 29167530633) (lf 17478145039400) (lf 29167530633) (lf 29167530633)) (node (lf 47539877) (lf 16246163167282) (lf 47539877) (lf 47539877)) (node (lf 56994505) (lf 16798732839016) (lf 56994505) (lf 56994505)) (lf 204069))) (node (node (node (lf 43851399) (lf 30107578392) (lf 43851399) (lf 43851399)) (node (lf 8104935117636742) (lf 27432884296) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 102083) (lf 8390116636153864) (lf 102083) (lf 102083)) (node (lf 28625477) (lf 7331292299425840) (lf 28625477) (lf 28625477))) (node (node (lf 73231) (lf 7259957187075088) (lf 73231) (lf 73231)) (node (lf 14642600485) (lf 15971275821070) (lf 14642600485) (lf 14642600485)) (node (lf 5984585725245949964) (lf 16376747580430) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 16317982808236)) (node (node (lf 40708755) (lf 12804386476060) (lf 40708755) (lf 40708755)) (node (lf 16378903743630) (lf 15347303863334) (lf 16378903743630) (lf 16378903743630)) (node (lf 43603) (lf 16789606033444) (lf 43603) (lf 43603)) (lf 65918651)) (node (node (lf 9998691925767188) (lf 17483245332520) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 93751) (lf 31730751550) (lf 93751) (lf 93751)) (node (lf 128733) (lf 8596691142857764) (lf 128733) (lf 128733)) (lf 207153))) (node (node (node (lf 27017941639) (lf 12531146714164) (lf 27017941639) (lf 27017941639)) (node (lf 31317118629) (lf 130272) (lf 31317118629) (lf 31317118629)) (node (lf 8036632798268098) (lf 12253578421260) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 118375) (lf 8316454993688626) (lf 118375) (lf 118375))) (node (node (lf 27824823943) (lf 17481628422160) (lf 27824823943) (lf 27824823943)) (node (lf 31855040141) (lf 28358769684) (lf 31855040141) (lf 31855040141)) (node (lf 31863442061) (lf 11703824700436) (lf 31863442061) (lf 31863442061)) (lf 29153873)) (node (node (lf 14588969297028) (lf 12806265531420) (lf 14588969297028) (lf 14588969297028)) (node (lf 46489233) (lf 16795915839526) (lf 46489233) (lf 46489233)) (node (lf 7755433910044820) (lf 12255731147824) (lf 7755433910044820) (lf 7755433910044820)) (lf 205711)) (node (node (lf 15277240429710) (lf 17482172635180) (lf 15277240429710) (lf 15277240429710)) (node (lf 24474898584) (lf 16798746208360) (lf 24474898584) (lf 24474898584)) (node (lf 47693) (lf 8386821859342372) (lf 47693) (lf 47693)) (lf 209815))))) (node (node (node (node (node (lf 9735) (lf 209221) (lf 9735) (lf 9735)) (node (lf 59064991) (lf 7471479764576302) (lf 59064991) (lf 59064991)) (node (lf 8471209515) (lf 16799286225004) (lf 8471209515) (lf 8471209515)) (node (lf 58043085) (lf 8600951750447140) (lf 58043085) (lf 58043085))) (node (node (lf 27022140041) (lf 14592999467062) (lf 27022140041) (lf 27022140041)) (node (lf 61166247) (lf 15344343197704) (lf 61166247) (lf 61166247)) (node (lf 20746823) (lf 16239308101644) (lf 20746823) (lf 20746823)) (node (lf 61198023) (lf 16243057785916) (lf 61198023) (lf 61198023))) (node (node (lf 7259959083474570) (lf 66658320) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 31859235493) (lf 16246155302932) (lf 31859235493) (lf 31859235493)) (node (lf 8318658068976780) (lf 14315164835860) (lf 8318658068976780) (lf 8318658068976780)) (lf 56913)) (node (node (lf 14430743) (lf 48788508) (lf 14430743) (lf 14430743)) (node (lf 91699) (lf 14525087119402) (lf 91699) (lf 91699)) (node (lf 48729) (lf 15966582919216) (lf 48729) (lf 48729)) (lf 203021))) (node (node (node (lf 3412485) (lf 214359) (lf 3412485) (lf 3412485)) (node (lf 5262036981152760836) (lf 15418174501940) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8202775085) (lf 15964429144072) (lf 8202775085) (lf 8202775085)) (node (lf 51779) (lf 16789862906918) (lf 51779) (lf 51779))) (node (node (lf 40705675) (lf 6554757911556112) (lf 40705675) (lf 40705675)) (node (lf 5372023466279846922) (lf 15972884860936) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 31327621829) (lf 8174475453420556) (lf 31327621829) (lf 31327621829)) (node (lf 120427) (lf 8601373194116200) (lf 120427) (lf 120427))) (node (node (lf 9575653213215752) (lf 7048714587756568) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 14911036967) (lf 55394366) (lf 14911036967) (lf 14911036967)) (node (lf 8389164252630158) (lf 6274932737073172) (lf 8389164252630158) (lf 8389164252630158)) (lf 65923827)) (node (node (lf 19253271211016) (lf 7471889933956126) (lf 19253271211016) (lf 19253271211016)) (node (lf 15719492147) (lf 15972895346736) (lf 15719492147) (lf 15719492147)) (node (lf 126687) (lf 31180509246) (lf 126687) (lf 126687)) (lf 217373))) (node (node (node (lf 51718789) (lf 215421) (lf 51718789) (lf 51718789)) (node (lf 5299825684777029154) (lf 28501911606) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8471211567) (lf 12112897794056) (lf 8471211567) (lf 8471211567)) (node (lf 124651) (lf 8386822664648746) (lf 124651) (lf 124651))) (node (node (lf 27560057483) (lf 6555170228419600) (lf 27560057483) (lf 27560057483)) (node (lf 8200149547) (lf 15346492262414) (lf 8200149547) (lf 8200149547)) (node (lf 53843595) (lf 8597924872222732) (lf 53843595) (lf 53843595)) (lf 121453)) (node (node (lf 28097979021) (lf 27420301336) (lf 28097979021) (lf 28097979021)) (node (lf 32124526251) (lf 14526159292452) (lf 32124526251) (lf 32124526251)) (node (lf 28105872017) (lf 8601224480872468) (lf 28105872017) (lf 28105872017)) (lf 66973427)) (node (node (lf 15481371) (lf 7049678807921704) (lf 15481371) (lf 15481371)) (node (lf 49638053) (lf 14526165583932) (lf 49638053) (lf 49638053)) (node (lf 15422343712920) (lf 6626091413294116) (lf 15422343712920) (lf 15422343712920)) (lf 202023))) (node (node (node (lf 70153) (lf 99868) (lf 70153) (lf 70153)) (node (lf 14103629349) (lf 66687048) (lf 14103629349) (lf 14103629349)) (node (lf 5840189336398889988) (lf 6624438924614668) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62247653) (lf 16378886650928) (lf 62247653) (lf 62247653))) (node (node (lf 21378702987) (lf 6556819495873552) (lf 21378702987) (lf 21378702987)) (node (lf 14645746213) (lf 16385203297294) (lf 14645746213) (lf 14645746213)) (node (lf 28105348749) (lf 6626775655276558) (lf 28105348749) (lf 28105348749)) (lf 34288291535)) (node (node (lf 3898878483) (lf 12804923349020) (lf 3898878483) (lf 3898878483)) (node (lf 6589010449) (lf 15349719791654) (lf 6589010449) (lf 6589010449)) (node (lf 108179) (lf 15965240741926) (lf 108179) (lf 108179)) (lf 30726717)) (node (node (lf 10069194215795726) (lf 24204306476) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 48064151) (lf 32807643198) (lf 48064151) (lf 48064151)) (node (lf 108235) (lf 8174890991509540) (lf 108235) (lf 108235)) (lf 214325)))) (node (node (node (node (lf 75397) (lf 212301) (lf 75397) (lf 75397)) (node (lf 59064977) (lf 25010140206) (lf 59064977) (lf 59064977)) (node (lf 25416263339) (lf 6202088480577544) (lf 25416263339) (lf 25416263339)) (node (lf 115423) (lf 6626778876502054) (lf 115423) (lf 115423))) (node (node (lf 7048439726935172) (lf 48842298) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31319216805) (lf 14522125405192) (lf 31319216805) (lf 31319216805)) (node (lf 54365831) (lf 6203738284902412) (lf 54365831) (lf 54365831)) (node (lf 62770855) (lf 8177093236006972) (lf 62770855) (lf 62770855))) (node (node (lf 2285640201) (lf 6132958833949720) (lf 2285640201) (lf 2285640201)) (node (lf 8316454742348964) (lf 16797521733652) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 14919441935) (lf 5851895635134484) (lf 14919441935) (lf 14919441935)) (lf 28627537)) (node (node (lf 40185479) (lf 34145344540) (lf 40185479) (lf 40185479)) (node (lf 5516420680164066322) (lf 14526160865322) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 42567) (lf 12943194355762) (lf 42567) (lf 42567)) (lf 213265))) (node (node (node (lf 18094597) (lf 221531) (lf 18094597) (lf 18094597)) (node (lf 24338846373) (lf 27427641396) (lf 24338846373) (lf 24338846373)) (node (lf 16021037) (lf 6203737748031496) (lf 16021037) (lf 16021037)) (node (lf 54851) (lf 6274935689863210) (lf 54851) (lf 54851))) (node (node (lf 53302923) (lf 15413601644560) (lf 53302923) (lf 53302923)) (node (lf 31587130027) (lf 16795907975176) (lf 31587130027) (lf 31587130027)) (node (lf 29180138121) (lf 6626775386841100) (lf 29180138121) (lf 29180138121)) (lf 32298539)) (node (node (lf 23794622093) (lf 6415533324393496) (lf 23794622093) (lf 23794622093)) (node (lf 8468059687) (lf 32791128159) (lf 8468059687) (lf 8468059687)) (node (lf 21274189) (lf 8315626333429780) (lf 21274189) (lf 21274189)) (lf 65922739)) (node (node (lf 42283671) (lf 27690310686) (lf 42283671) (lf 42283671)) (node (lf 8201194005) (lf 16797529073712) (lf 8201194005) (lf 8201194005)) (node (lf 126615) (lf 15969267273796) (lf 126615) (lf 126615)) (lf 213279))) (node (node (node (lf 3936775) (lf 13421542128656) (lf 3936775) (lf 3936775)) (node (lf 31050257063) (lf 27429214266) (lf 31050257063) (lf 31050257063)) (node (lf 96945) (lf 7331286930716680) (lf 96945) (lf 96945)) (node (lf 124579) (lf 8390121199556650) (lf 124579) (lf 124579))) (node (node (lf 27560057477) (lf 6555857423192080) (lf 27560057477) (lf 27560057477)) (node (lf 6051088909) (lf 15347297571854) (lf 6051088909) (lf 6051088909)) (node (lf 14649955909) (lf 8390117173024780) (lf 14649955909) (lf 14649955909)) (lf 28613165)) (node (node (lf 6203464102779016) (lf 58798104) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 23533014671) (lf 16246159497252) (lf 23533014671) (lf 23533014671)) (node (lf 30253882001) (lf 12254120535076) (lf 30253882001) (lf 30253882001)) (lf 17487962426550)) (node (node (lf 49102491) (lf 17481634713640) (lf 49102491) (lf 49102491)) (node (lf 64318117) (lf 16247776401468) (lf 64318117) (lf 64318117)) (node (lf 42571) (lf 6204153822991396) (lf 42571) (lf 42571)) (lf 203051))) (node (node (node (lf 9804456457) (lf 30107581470) (lf 9804456457) (lf 9804456457)) (node (lf 6587435529) (lf 66689100) (lf 6587435529) (lf 6587435529)) (node (lf 27567426181) (lf 6202638773266444) (lf 27567426181) (lf 27567426181)) (node (lf 64346853) (lf 8389847126954032) (lf 64346853) (lf 64346853))) (node (node (lf 23526186631) (lf 7190413076100112) (lf 23526186631) (lf 23526186631)) (node (lf 23801976461) (lf 14521860114452) (lf 23801976461) (lf 23801976461)) (node (lf 31864494789) (lf 7331287736023054) (lf 31864494789) (lf 31864494789)) (lf 17486886587566)) (node (node (lf 11422415381) (lf 34136414236) (lf 11422415381) (lf 11422415381)) (node (lf 12868137) (lf 14527770435622) (lf 12868137) (lf 12868137)) (node (lf 6128983214411523140) (lf 12942120613930) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 34291182814)) (node (node (lf 5155429569463331854) (lf 17479756706860) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 93877) (lf 16383606840388) (lf 93877) (lf 93877)) (node (lf 104091) (lf 8175028430464036) (lf 104091) (lf 104091)) (lf 212283)))) (node (node (node (node (lf 75399) (lf 216399) (lf 75399) (lf 75399)) (node (lf 22051) (lf 15420588857390) (lf 22051) (lf 22051)) (node (lf 33737762475) (lf 6624438387743752) (lf 33737762475) (lf 33737762475)) (node (lf 30255981217) (lf 8315628749348902) (lf 30255981217) (lf 30255981217))) (node (node (lf 3938827) (lf 54101582) (lf 3938827) (lf 3938827)) (node (lf 46486153) (lf 15348101308424) (lf 46486153) (lf 46486153)) (node (lf 14114132549) (lf 8314800625960972) (lf 14114132549) (lf 14114132549)) (node (lf 27562537) (lf 8319479992864828) (lf 27562537) (lf 27562537))) (node (node (lf 10876100105) (lf 21246262296) (lf 10876100105) (lf 10876100105)) (node (lf 8316454742345868) (lf 28364587050) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 6020685853485730830) (lf 6625951826855956) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 28615217)) (node (node (lf 41758343) (lf 22590017566) (lf 41758343) (lf 41758343)) (node (lf 6556824359486610) (lf 16246161070122) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 114393) (lf 25274907708) (lf 114393) (lf 114393)) (lf 206101))) (node (node (node (lf 37032581) (lf 205711) (lf 37032581) (lf 37032581)) (node (lf 30783396517) (lf 34150115380) (lf 30783396517) (lf 30783396517)) (node (lf 16017949) (lf 8385168833792008) (lf 16017949) (lf 16017949)) (node (lf 120549) (lf 8174891796815914) (lf 120549) (lf 120549))) (node (node (lf 10342375949) (lf 12388846811152) (lf 10342375949) (lf 10342375949)) (node (lf 31590276779) (lf 14522663326732) (lf 31590276779) (lf 31590276779)) (node (lf 7614145052117128) (lf 8315625259687948) (lf 7614145052117128) (lf 7614145052117128)) (lf 62248651)) (node (node (lf 28089589385) (lf 15417630288920) (lf 28089589385) (lf 28089589385)) (node (lf 14914706987) (lf 15347303339044) (lf 14914706987) (lf 14914706987)) (node (lf 21274129) (lf 8597238751192084) (lf 21274129) (lf 21274129)) (lf 30714421)) (node (node (lf 40184457) (lf 66665502) (lf 40184457) (lf 40184457)) (node (lf 10840916898629652) (lf 14526162962482) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 23374361) (lf 16383194750032) (lf 23374361) (lf 23374361)) (lf 198949))) (node (node (node (lf 39654023) (lf 11222520970264) (lf 39654023) (lf 39654023)) (node (lf 6415535501558918) (lf 34150118458) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 49373344) (lf 8597924335351816) (lf 49373344) (lf 49373344)) (node (lf 30724709) (lf 8597242509288496) (lf 30724709) (lf 30724709))) (node (node (lf 14041896524426) (lf 7189451003418640) (lf 14041896524426) (lf 14041896524426)) (node (lf 14641550861) (lf 15349713500174) (lf 14641550861) (lf 14641550861)) (node (lf 14649952781) (lf 12940773718030) (lf 14649952781) (lf 14649952781)) (lf 31871060140)) (node (node (lf 13380115) (lf 30106205212) (lf 13380115) (lf 13380115)) (node (lf 12118160657550) (lf 16795915315236) (lf 12118160657550) (lf 12118160657550)) (node (lf 15421268400272) (lf 14315704852516) (lf 15421268400272) (lf 15421268400272)) (lf 66975467)) (node (node (lf 8194894349) (lf 17482440023080) (lf 8194894349) (lf 8194894349)) (node (lf 32932981397) (lf 16797532219452) (lf 32932981397) (lf 32932981397)) (node (lf 114397) (lf 8174478674646052) (lf 114397) (lf 114397)) (lf 198961))) (node (node (node (lf 4758337232222555140) (lf 12530341407790) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 23800925861) (lf 66690126) (lf 23800925861) (lf 23800925861)) (node (lf 28642216581) (lf 11291505739788) (lf 28642216581) (lf 28642216581)) (node (lf 64342693) (lf 12943168665650) (lf 64342693) (lf 64342693))) (node (node (lf 27829019279) (lf 7261743893483536) (lf 27829019279) (lf 27829019279)) (node (lf 31855040165) (lf 15348104454164) (lf 31855040165) (lf 31855040165)) (node (lf 31864494733) (lf 8319473818849294) (lf 31864494733) (lf 31864494733)) (lf 8953285932850350)) (node (node (lf 28635902613) (lf 12805997094940) (lf 28635902613) (lf 28635902613)) (node (lf 46489261) (lf 16247770634278) (lf 46489261) (lf 46489261)) (node (lf 32941386389) (lf 16240655521834) (lf 32941386389) (lf 32941386389)) (lf 197891)) (node (node (lf 7821947101064334) (lf 7473128763594796) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 92841) (lf 16248990390376) (lf 92841) (lf 92841)) (node (lf 24422989) (lf 7331290688813092) (lf 24422989) (lf 24422989)) (lf 203069)))) (node (node (node (node (lf 99979) (lf 214357) (lf 99979) (lf 99979)) (node (lf 87715) (lf 28499814446) (lf 87715) (lf 87715)) (node (lf 17205151224986) (lf 11703821554696) (lf 17205151224986) (lf 17205151224986)) (node (lf 15491736379552) (lf 8175715893671974) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 37558923) (lf 114755) (lf 37558923) (lf 37558923)) (node (lf 87595) (lf 15349711927304) (lf 87595) (lf 87595)) (node (lf 5912387943877872708) (lf 6626088192068620) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16042568028328) (lf 8601229849581628) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 10884489741) (lf 7189177199251480) (lf 10884489741) (lf 10884489741)) (node (lf 6589011471) (lf 29977296946) (lf 6589011471) (lf 6589011471)) (node (lf 32132402831) (lf 8174201649253396) (lf 32132402831) (lf 32132402831)) (lf 41521)) (node (node (lf 19244814706696) (lf 23395327006) (lf 19244814706696) (lf 19244814706696)) (node (lf 8527424342803602) (lf 15348380230704) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 108231) (lf 16243071440956) (lf 108231) (lf 108231)) (lf 220441))) (node (node (node (lf 39131781) (lf 199555) (lf 39131781) (lf 39131781)) (node (lf 8033879178167428) (lf 15420590954550) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 49641133) (lf 8314937528044552) (lf 49641133) (lf 49641133)) (node (lf 120551) (lf 12942094923818) (lf 120551) (lf 120551))) (node (node (lf 4830535838627795972) (lf 37763088) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 8245948021818506) (lf 16247763818508) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8177645701662856) (lf 7331287467587596) (lf 8177645701662856) (lf 8177645701662856)) (lf 62772907)) (node (node (lf 23794621065) (lf 7261744967225368) (lf 23794621065) (lf 23794621065)) (node (lf 14914706959) (lf 14525085546532) (lf 14914706959) (lf 14914706959)) (node (lf 28105874121) (lf 8598475701782548) (lf 28105874121) (lf 28105874121)) (lf 32946890932)) (node (node (lf 56967833) (lf 7049266491058216) (lf 56967833) (lf 56967833)) (node (lf 47539861) (lf 16383602121778) (lf 47539861) (lf 47539861)) (node (lf 56994457) (lf 16386952846444) (lf 56994457) (lf 56994457)) (lf 207141))) (node (node (node (lf 52240007) (lf 51195928) (lf 52240007) (lf 52240007)) (node (lf 8104935922943110) (lf 27701320776) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 104131) (lf 8601222870259720) (lf 104131) (lf 104131)) (node (lf 28625445) (lf 8175717235849264) (lf 28625445) (lf 28625445))) (node (node (lf 6316368399) (lf 15416554445840) (lf 6316368399) (lf 6316368399)) (node (lf 8200149517) (lf 15972886433806) (lf 8200149517) (lf 8200149517)) (node (lf 5984586550283113484) (lf 6625951021549582) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 31869474988)) (node (node (lf 47000211) (lf 14041341775900) (lf 47000211) (lf 47000211)) (node (lf 16378768215182) (lf 15348109172774) (lf 16378768215182) (lf 16378768215182)) (node (lf 42515) (lf 11704633152550) (lf 42515) (lf 42515)) (lf 17488499299514)) (node (node (lf 9998691925767180) (lf 58806312) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 8470160935) (lf 31733897278) (lf 8470160935) (lf 8470160935)) (node (lf 113307) (lf 6274934884556836) (lf 113307) (lf 113307)) (lf 197939))) (node (node (node (lf 20573393541) (lf 14592731031604) (lf 20573393541) (lf 20573393541)) (node (lf 46486183) (lf 15343269451784) (lf 46486183) (lf 46486183)) (node (lf 7473132551373956) (lf 12940773193740) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27577895) (lf 8597929972496434) (lf 27577895) (lf 27577895))) (node (node (lf 27829026447) (lf 7262018771392528) (lf 27829026447) (lf 27829026447)) (node (lf 23801973389) (lf 29969382420) (lf 23801973389) (lf 23801973389)) (node (lf 31867640461) (lf 12116141563924) (lf 31867640461) (lf 31867640461)) (lf 29153841)) (node (node (lf 14592728181394) (lf 47737884) (lf 14592728181394) (lf 14592728181394)) (node (lf 46488233) (lf 16797526452262) (lf 46488233) (lf 46488233)) (node (lf 8600134121530516) (lf 12942925920304) (lf 8600134121530516) (lf 8600134121530516)) (lf 206083)) (node (node (lf 15277104901262) (lf 27693980716) (lf 15277104901262) (lf 15277104901262)) (node (lf 95803) (lf 16798749354088) (lf 95803) (lf 95803)) (node (lf 24418845) (lf 8597928093448228) (lf 24418845) (lf 24418845)) (lf 222127))))) (node (node (node (node (node (lf 4650039322884967428) (lf 213321) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 42283665) (lf 24204830766) (lf 42283665) (lf 42283665)) (node (lf 5660817894048293914) (lf 16799551514734) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 30122813644) (lf 8390120394250276) (lf 30122813644) (lf 30122813644))) (node (node (lf 5921439234722948) (lf 30112564790) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 31317118601) (lf 29972566024) (lf 31317118601) (lf 31317118601)) (node (lf 54366919) (lf 16376747056140) (lf 54366919) (lf 54366919)) (node (lf 61197991) (lf 16380497263676) (lf 61197991) (lf 61197991))) (node (node (lf 7259959083474566) (lf 30104631320) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 31855037069) (lf 16247765915668) (lf 31855037069) (lf 31855037069)) (node (lf 8318657665534092) (lf 15964432289812) (lf 8318657665534092) (lf 8318657665534092)) (lf 56881)) (node (node (lf 14433815) (lf 52465692) (lf 14433815) (lf 14433815)) (node (lf 7933291059) (lf 15349720840234) (lf 7933291059) (lf 7933291059)) (node (lf 45639) (lf 16241460828208) (lf 45639) (lf 45639)) (lf 204045))) (node (node (node (lf 9703941) (lf 210267) (lf 9703941) (lf 9703941)) (node (lf 5263726381306497570) (lf 25011713076) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8202775069) (lf 16239307053064) (lf 8202775069) (lf 8202775069)) (node (lf 54887) (lf 8319477040074790) (lf 54887) (lf 54887))) (node (node (lf 44899979) (lf 7047339124469776) (lf 44899979) (lf 44899979)) (node (lf 5372024290913567754) (lf 16246152157192) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 28104297097) (lf 8315212942824460) (lf 28104297097) (lf 28104297097)) (node (lf 29153899) (lf 8601373730987116) (lf 29153899) (lf 29153899))) (node (node (lf 9575653213214728) (lf 7189452077160472) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 8468585999) (lf 31193907304) (lf 8468585999) (lf 8468585999)) (node (lf 8389164117101710) (lf 6626776460582932) (lf 8389164117101710) (lf 8389164117101710)) (lf 64349875)) (node (node (lf 19253271209992) (lf 25005945886) (lf 19253271209992) (lf 19253271209992)) (node (lf 7126927893) (lf 16246162642992) (lf 7126927893) (lf 7126927893)) (node (lf 114327) (lf 31717382206) (lf 114327) (lf 114327)) (lf 218397))) (node (node (node (lf 51726981) (lf 219517) (lf 51726981) (lf 51726981)) (node (lf 5299825134215644166) (lf 58813494) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8471211551) (lf 8174887233413128) (lf 8471211551) (lf 8471211551)) (node (lf 120515) (lf 16240641866794) (lf 120515) (lf 120515))) (node (node (lf 23257750149) (lf 21244165136) (lf 23257750149) (lf 23257750149)) (node (lf 6588487181) (lf 14522126978062) (lf 6588487181) (lf 6588487181)) (node (lf 54367883) (lf 8316999649232908) (lf 54367883) (lf 54367883)) (lf 55885)) (node (node (lf 23798817417) (lf 27688737816) (lf 23798817417) (lf 23798817417)) (node (lf 23802498703) (lf 14527769911332) (lf 23802498703) (lf 23802498703)) (node (lf 30253883025) (lf 11429486808100) (lf 30253883025) (lf 30253883025)) (lf 66973415)) (node (node (lf 15482395) (lf 25008567336) (lf 15482395) (lf 15482395)) (node (lf 49638037) (lf 15971287879740) (lf 49638037) (lf 49638037)) (node (lf 47691) (lf 8174203796737060) (lf 47691) (lf 47691)) (lf 207143))) (node (node (node (lf 3359904263) (lf 11979107884062) (lf 3359904263) (lf 3359904263)) (node (lf 6587436553) (lf 27702369356) (lf 6587436553) (lf 6587436553)) (node (lf 5840189336935760900) (lf 11015017211916) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64344805) (lf 8176266991667248) (lf 64344805) (lf 64344805))) (node (node (lf 23526186635) (lf 24465402896) (lf 23526186635) (lf 23526186635)) (node (lf 14641547789) (lf 16795909548046) (lf 14641547789) (lf 14641547789)) (node (lf 31863445189) (lf 12113703100430) (lf 31863445189) (lf 31863445189)) (lf 34288291503)) (node (node (lf 7121154581) (lf 14041878648860) (lf 7121154581) (lf 7121154581)) (node (lf 12869161) (lf 28363488294) (lf 12869161) (lf 12869161)) (node (lf 109141) (lf 16377557605414) (lf 109141) (lf 109141)) (lf 13378460767533116)) (node (node (lf 10069198377858070) (lf 6556823253969964) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 64843443) (lf 15971289976900) (lf 64843443) (lf 64843443)) (node (lf 128723) (lf 8315628480913444) (lf 128723) (lf 128723)) (lf 213303)))) (node (node (node (node (lf 83589) (lf 216397) (lf 83589) (lf 83589)) (node (lf 15414813339792) (lf 17479757231150) (lf 15414813339792) (lf 15414813339792)) (node (lf 25416259227) (lf 6624300948789256) (lf 25416259227) (lf 25416259227)) (node (lf 114383) (lf 12116924325926) (lf 114383) (lf 114383))) (node (node (lf 7048439728771718) (lf 51213370) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 44386953) (lf 15346759126024) (lf 44386953) (lf 44386953)) (node (lf 8106588688450694) (lf 6625950753114124) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64868007) (lf 8317830725410876) (lf 64868007) (lf 64868007))) (node (node (lf 6581132813) (lf 6344065068055576) (lf 6581132813) (lf 6581132813)) (node (lf 8315629705185420) (lf 28363014180) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 6020685853485732934) (lf 5992633124538388) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 28627505)) (node (node (lf 48050839) (lf 55617564) (lf 48050839) (lf 48050839)) (node (lf 5516420955041973266) (lf 14527771484202) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 36375) (lf 23932730418) (lf 36375) (lf 36375)) (lf 216337))) (node (node (node (lf 9710085) (lf 207763) (lf 9710085) (lf 9710085)) (node (lf 30781297317) (lf 27696077876) (lf 30781297317) (lf 30781297317)) (node (lf 16021021) (lf 6625950216243208) (lf 16021021) (lf 16021021)) (node (lf 58947) (lf 6626779413372970) (lf 58947) (lf 58947))) (node (node (lf 7118946179815563) (lf 20438855696) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 25144153739) (lf 16797518587912) (lf 25144153739) (lf 25144153739)) (node (lf 31327621769) (lf 6908250365648908) (lf 31327621769) (lf 31327621769)) (lf 28087851)) (node (node (lf 28089589389) (lf 15416556543000) (lf 28089589389) (lf 28089589389)) (node (lf 6319525391) (lf 14522132745252) (lf 6319525391) (lf 6319525391)) (node (lf 10892384785) (lf 8597101312237588) (lf 10892384785) (lf 10892384785)) (lf 8813030826419378)) (node (node (lf 40185481) (lf 28495620126) (lf 40185481) (lf 40185481)) (node (lf 15719492133) (lf 14525089216562) (lf 15719492133) (lf 15719492133)) (node (lf 8670640303869078) (lf 16244145182788) (lf 8670640303869078) (lf 8670640303869078)) (lf 215327))) (node (node (node (lf 10228231) (lf 12528860032016) (lf 10228231) (lf 10228231)) (node (lf 24607805063) (lf 27697650746) (lf 24607805063) (lf 24607805063)) (node (lf 96929) (lf 8175711867140104) (lf 96929) (lf 96929)) (node (lf 100003) (lf 8601227433662506) (lf 100003) (lf 100003))) (node (node (lf 11839114384516) (lf 7470651104317456) (lf 11839114384516) (lf 11839114384516)) (node (lf 14641550885) (lf 15348102881294) (lf 14641550885) (lf 14641550885)) (node (lf 14651005509) (lf 8601223407130636) (lf 14651005509) (lf 14651005509)) (lf 31871310509)) (node (node (lf 7330463521249416) (lf 34150101016) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 32123999911) (lf 16247770109988) (lf 32123999911) (lf 32123999911)) (node (lf 30253879953) (lf 12941315307556) (lf 30253879953) (lf 30253879953)) (lf 128635)) (node (node (lf 49100435) (lf 7473128226723880) (lf 49100435) (lf 49100435)) (node (lf 64318101) (lf 16383604743228) (lf 64318101) (lf 64318101)) (node (lf 63051) (lf 6274522567693348) (lf 63051) (lf 63051)) (lf 204075))) (node (node (node (lf 9808650761) (lf 51199006) (lf 9808650761) (lf 9808650761)) (node (lf 14105727525) (lf 28508203086) (lf 14105727525) (lf 14105727525)) (node (lf 30791799493) (lf 6624851241478156) (lf 30791799493) (lf 30791799493)) (node (lf 62245573) (lf 8600953361059888) (lf 62245573) (lf 62245573))) (node (node (lf 27821153927) (lf 25002275856) (lf 27821153927) (lf 27821153927)) (node (lf 31856089771) (lf 14522128550932) (lf 31856089771) (lf 31856089771)) (node (lf 28105345677) (lf 8175712672446478) (lf 28105345677) (lf 28105345677)) (lf 16455422287022)) (node (node (lf 4974933053049678340) (lf 14179586563100) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 12868113) (lf 15971282112550) (lf 12868113) (lf 12868113)) (node (lf 6128138514200037396) (lf 22858988586) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 34291178718)) (node (node (lf 21650814607) (lf 7191378906877996) (lf 21650814607) (lf 21650814607)) (node (lf 48065193) (lf 16795923703876) (lf 48065193) (lf 48065193)) (node (lf 128667) (lf 8315765919867940) (lf 128667) (lf 128667)) (lf 217403)))) (node (node (node (node (lf 99975) (lf 221519) (lf 99975) (lf 99975)) (node (lf 26147) (lf 17482173159470) (lf 26147) (lf 26147)) (node (lf 12944407090330) (lf 11015016163336) (lf 12944407090330) (lf 12944407090330)) (node (lf 15491736383696) (lf 8175028698899494) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 11278859) (lf 55674452) (lf 11278859) (lf 11278859)) (node (lf 31319216777) (lf 14523736024072) (lf 31319216777) (lf 31319216777)) (node (lf 10890807817) (lf 8385169370662924) (lf 10890807817) (lf 10890807817)) (node (lf 31332864681) (lf 8389848737566780) (lf 31332864681) (lf 31332864681))) (node (node (lf 10884489743) (lf 6133646028722200) (lf 10884489743) (lf 10884489743)) (node (lf 89647) (lf 29975199786) (lf 89647) (lf 89647)) (node (lf 32132931275) (lf 8174064210298900) (lf 32132931275) (lf 32132931275)) (lf 53841)) (node (node (lf 48053911) (lf 17477337108510) (lf 48053911) (lf 48053911)) (node (lf 8527424343074466) (lf 16383600024618) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 111303) (lf 13494292351036) (lf 111303) (lf 111303)) (lf 211225))) (node (node (node (lf 39129733) (lf 218023) (lf 39129733) (lf 39129733)) (node (lf 30781295237) (lf 66676788) (lf 30781295237) (lf 30781295237)) (node (lf 16013853) (lf 6203875186985992) (lf 16013853) (lf 16013853)) (node (lf 124645) (lf 8315629286219818) (lf 124645) (lf 124645))) (node (node (lf 10346570253) (lf 12801165244432) (lf 10346570253) (lf 10346570253)) (node (lf 6556273527833738) (lf 15348102357004) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 8177095005538440) (lf 8597100238495756) (lf 8177095005538440) (lf 8177095005538440)) (lf 62248619)) (node (node (lf 28093784719) (lf 24467500056) (lf 28093784719) (lf 28093784719)) (node (lf 14910510607) (lf 14523474927652) (lf 14910510607) (lf 14910510607)) (node (lf 21273161) (lf 8316450967156756) (lf 21273161) (lf 21273161)) (lf 32943483573)) (node (node (lf 56963733) (lf 23129511976) (lf 56963733) (lf 56963733)) (node (lf 10844766129644564) (lf 14527773581362) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 23368217) (lf 16248977021032) (lf 23368217) (lf 23368217)) (lf 199973))) (node (node (node (lf 43848327) (lf 12391423174680) (lf 43848327) (lf 43848327)) (node (lf 8104935923207842) (lf 66679866) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 35395) (lf 8319473013542920) (lf 35395) (lf 35395)) (node (lf 27576869) (lf 12942900230192) (lf 27576869) (lf 27576869))) (node (node (lf 14041895736452) (lf 23123220496) (lf 14041895736452) (lf 14041895736452)) (node (lf 8200149541) (lf 28357196814) (lf 8200149541) (lf 8200149541)) (node (lf 5984586550283113540) (lf 21512092686) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 16317982808236)) (node (node (lf 4938833749578622995) (lf 41434140) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 16378903745702) (lf 16797525927972) (lf 16378903745702) (lf 16378903745702)) (node (lf 15421268398224) (lf 15964972306468) (lf 15421268398224) (lf 15421268398224)) (lf 66975419)) (node (node (lf 9996488740972556) (lf 15421661030440) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 32930876053) (lf 31193878590) (lf 32930876053) (lf 32930876053)) (node (lf 113363) (lf 8315216164049956) (lf 113363) (lf 113363)) (lf 201009))) (node (node (node (lf 4758337233296296964) (lf 30110467630) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 44388005) (lf 58828884) (lf 44388005) (lf 44388005)) (node (lf 30789700229) (lf 11703822603276) (lf 30789700229) (lf 30789700229)) (node (lf 60132005) (lf 7331292567861298) (lf 60132005) (lf 60132005))) (node (node (lf 23529856651) (lf 7472850127589392) (lf 23529856651) (lf 23529856651)) (node (lf 25412589197) (lf 14523739169812) (lf 25412589197) (lf 25412589197)) (node (lf 31867640517) (lf 11291507836948) (lf 31867640517) (lf 31867640517)) (lf 29153897)) (node (node (lf 28635900549) (lf 30111983644) (lf 28635900549) (lf 28635900549)) (node (lf 23802501777) (lf 16383598976038) (lf 23802501777) (lf 23802501777)) (node (lf 32939281045) (lf 16378094476330) (lf 32939281045) (lf 32939281045)) (lf 201987)) (node (node (lf 15277240431766) (lf 15420588333100) (lf 15277240431766) (lf 15277240431766)) (node (lf 92825) (lf 16248993536104) (lf 92825) (lf 92825)) (node (lf 47701) (lf 8175715625236516) (lf 47701) (lf 47701)) (lf 205117)))) (node (node (node (node (lf 83603) (lf 217429) (lf 83603) (lf 83603)) (node (lf 91811) (lf 58809390) (lf 91811) (lf 91811)) (node (lf 8809037429298330) (lf 12116138418184) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 15491735330976) (lf 8316453383075878) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 40704651) (lf 114883) (lf 40704651) (lf 40704651)) (node (lf 7931189803) (lf 28355623944) (lf 7931189803) (lf 7931189803)) (node (lf 5911824443228325896) (lf 8174200575511564) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16042568028328) (lf 8317831799152708) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 10884489737) (lf 7470652178059288) (lf 10884489737) (lf 10884489737)) (node (lf 14911036971) (lf 25274918460) (lf 14911036971) (lf 14911036971)) (node (lf 8389164252632262) (lf 6204151675507732) (lf 8389164252632262) (lf 8389164252632262)) (lf 124531)) (node (node (lf 9857674860046344) (lf 17478142417950) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 92725) (lf 14525088692272) (lf 92725) (lf 92725)) (node (lf 126675) (lf 16792827258940) (lf 126675) (lf 126675)) (lf 211229))) (node (node (node (lf 43326085) (lf 201607) (lf 43326085) (lf 43326085)) (node (lf 8034428933981316) (lf 27428165686) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 25416264365) (lf 8385306272746504) (lf 25416264365) (lf 25416264365)) (node (lf 124647) (lf 7331291494119466) (lf 124647) (lf 124647))) (node (node (lf 4830535840238408708) (lf 34129066000) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 8245948290253962) (lf 16797519636492) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 104011) (lf 8175712404011020) (lf 104011) (lf 104011)) (lf 65918635)) (node (node (lf 28089588361) (lf 7472851201331224) (lf 28089588361) (lf 28089588361)) (node (lf 5444222897855681550) (lf 15349719267364) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 30253883085) (lf 8599300335509524) (lf 30253883085) (lf 30253883085)) (lf 16868812368052)) (node (node (lf 56963721) (lf 24203257896) (lf 56963721) (lf 56963721)) (node (lf 64318131) (lf 16795918985266) (lf 64318131) (lf 64318131)) (node (lf 59093705) (lf 16799269709932) (lf 59093705) (lf 59093705)) (lf 208165))) (node (node (node (lf 43855495) (lf 27431573532) (lf 43855495) (lf 43855495)) (node (lf 86569) (lf 28506630216) (lf 86569) (lf 86569)) (node (lf 100933) (lf 11014211902476) (lf 100933) (lf 100933)) (node (lf 30722629) (lf 8316454725253168) (lf 30722629) (lf 30722629))) (node (node (lf 10611335695) (lf 23391656976) (lf 10611335695) (lf 10611335695)) (node (lf 14645748269) (lf 16246153730062) (lf 14645748269) (lf 14645748269)) (node (lf 5984586549879670796) (lf 6626088460504078) (lf 5984586549879670796) (lf 5984586549879670796)) (lf 122479)) (node (node (lf 47001235) (lf 14591099686940) (lf 47001235) (lf 47001235)) (node (lf 90673) (lf 14523743888422) (lf 90673) (lf 90673)) (node (lf 109267) (lf 12941583743014) (lf 109267) (lf 109267)) (lf 60013)) (node (node (lf 5119330265992800268) (lf 34150109224) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 10915272581735446) (lf 31999188030) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 114379) (lf 6626778608066596) (lf 114379) (lf 114379)) (lf 199987))) (node (node (node (lf 27015844485) (lf 30112040500) (lf 27015844485) (lf 27015844485)) (node (lf 23800925833) (lf 14518904167432) (lf 23800925833) (lf 23800925833)) (node (lf 8036082504795268) (lf 21511568396) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 29150759) (lf 16241715608626) (lf 29150759) (lf 29150759))) (node (node (lf 6132957785691270) (lf 27418204176) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 31856089765) (lf 14526155098132) (lf 31856089765) (lf 31856089765)) (node (lf 8318658068976836) (lf 12253580518420) (lf 8318658068976836) (lf 8318658068976836)) (lf 56937)) (node (node (lf 14592727393412) (lf 14043757704220) (lf 14592727393412) (lf 14592727393412)) (node (lf 46488209) (lf 14523476500522) (lf 46488209) (lf 46488209)) (node (lf 8599858840176788) (lf 23664294960) (lf 8599858840176788) (lf 8599858840176788)) (lf 207763)) (node (node (lf 21650813585) (lf 28499290156) (lf 21650813585) (lf 21650813585)) (node (lf 8471737907) (lf 16386966215788) (lf 8471737907) (lf 8471737907)) (node (lf 47645) (lf 8317827504185380) (lf 47645) (lf 47645)) (lf 198981))))) (node (node (node (node (node (lf 69253) (lf 214345) (lf 69253) (lf 69253)) (node (lf 30241272465) (lf 24473267246) (lf 30241272465) (lf 30241272465)) (node (lf 5660817894048289818) (lf 11013942417416) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 48719) (lf 8601226628356132) (lf 48719) (lf 48719))) (node (node (lf 7047339141565572) (lf 47793718) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 46486181) (lf 14521856968712) (lf 46486181) (lf 46486181)) (node (lf 60658375) (lf 16789063919628) (lf 60658375) (lf 60658375)) (node (lf 64872167) (lf 7331843665856572) (lf 64872167) (lf 64872167))) (node (node (lf 7259959083209862) (lf 39860248) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 31859235469) (lf 16383594257428) (lf 31859235469) (lf 31859235469)) (node (lf 8318658068973708) (lf 16239310198804) (lf 8318658068973708) (lf 8318658068973708)) (lf 29139505)) (node (node (lf 40185491) (lf 53516316) (lf 40185491) (lf 40185491)) (node (lf 5514450355327091730) (lf 28364536874) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 61017) (lf 16378899782704) (lf 61017) (lf 61017)) (lf 206093))) (node (node (node (lf 5511685) (lf 212315) (lf 5511685) (lf 5511685)) (node (lf 5263725831013024772) (lf 26890768436) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 16021045) (lf 16789062871048) (lf 16021045) (lf 16021045)) (node (lf 58983) (lf 8389845784776742) (lf 58983) (lf 58983))) (node (node (lf 53288587) (lf 7258445358575632) (lf 53288587) (lf 53288587)) (node (lf 25144679083) (lf 16247762769928) (lf 25144679083) (lf 25144679083)) (node (lf 31325522569) (lf 8385581687526412) (lf 31325522569) (lf 31325522569)) (lf 28628523)) (node (node (lf 19499129481) (lf 23125317656) (lf 19499129481) (lf 19499129481)) (node (lf 14914708015) (lf 31197053032) (lf 14914708015) (lf 14914708015)) (node (lf 107089) (lf 7330463907602452) (lf 107089) (lf 107089)) (lf 65924851)) (node (node (lf 40185493) (lf 26885001246) (lf 40185493) (lf 40185493)) (node (lf 15717393957) (lf 16247773255728) (lf 15717393957) (lf 15717393957)) (node (lf 126663) (lf 31985818686) (lf 126663) (lf 126663)) (lf 220445))) (node (node (node (lf 6907426824589445) (lf 221565) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 5299825684776764422) (lf 66677814) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8471207455) (lf 8315624722817032) (lf 8471207455) (lf 8471207455)) (node (lf 120483) (lf 8317828309491754) (lf 120483) (lf 120483))) (node (node (lf 27552717445) (lf 17475991256080) (lf 27552717445) (lf 27552717445)) (node (lf 14642600491) (lf 15346760698894) (lf 14642600491) (lf 14642600491)) (node (lf 8247326714725514) (lf 8317824282959884) (lf 8247326714725514) (lf 8247326714725514)) (lf 55853)) (node (node (lf 28093784713) (lf 15421656836120) (lf 28093784713) (lf 28093784713)) (node (lf 32124526247) (lf 15971281588260) (lf 32124526247) (lf 32124526247)) (node (lf 30253882057) (lf 11704364717092) (lf 30253882057) (lf 30253882057)) (lf 66973367)) (node (node (lf 41760403) (lf 7472853348814888) (lf 41760403) (lf 41760403)) (node (lf 64322229) (lf 15972898492476) (lf 64322229) (lf 64322229)) (node (lf 63069) (lf 8385310030842916) (lf 63069) (lf 63069)) (lf 197931))) (node (node (node (lf 3359904261) (lf 12391424747550) (lf 3359904261) (lf 3359904261)) (node (lf 14105727527) (lf 28507678796) (lf 14105727527) (lf 14105727527)) (node (lf 28642218693) (lf 5780426305054732) (lf 28642218693) (lf 28642218693)) (node (lf 61196997) (lf 8317004481071152) (lf 61196997) (lf 61196997))) (node (node (lf 27821153931) (lf 17479212493840) (lf 27821153931) (lf 27821153931)) (node (lf 14645746189) (lf 28361959444) (lf 14645746189) (lf 14645746189)) (node (lf 27567950477) (lf 12938336827406) (lf 27567950477) (lf 27567950477)) (lf 34288279215)) (node (node (lf 11416121877) (lf 14591636559900) (lf 11416121877) (lf 11416121877)) (node (lf 12869137) (lf 29974101030) (lf 12869137) (lf 12869137)) (node (lf 12504566293) (lf 12117486886954) (lf 12504566293) (lf 12504566293)) (lf 34291445487)) (node (node (lf 10069198377858062) (lf 24472742956) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 64843431) (lf 16246167885892) (lf 64843431) (lf 64843431)) (node (lf 108187) (lf 8597103459721252) (lf 108187) (lf 108187)) (lf 214327)))) (node (node (node (node (lf 99973) (lf 210255) (lf 99973) (lf 99973)) (node (lf 18979) (lf 7191379175313454) (lf 18979) (lf 18979)) (node (lf 33738290859) (lf 8172413332232200) (lf 33738290859) (lf 33738290859)) (node (lf 130783) (lf 7330466323521574) (lf 130783) (lf 130783))) (node (node (lf 7048439728771716) (lf 52528712) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 61166245) (lf 14522662278152) (lf 61166245) (lf 61166245)) (node (lf 102985) (lf 7329638200133644) (lf 102985) (lf 102985)) (node (lf 60657319) (lf 8388199470112828) (lf 60657319) (lf 60657319))) (node (node (lf 10876100109) (lf 7469964983286808) (lf 10876100109) (lf 10876100109)) (node (lf 8316454742348940) (lf 29973626916) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 6020121941324106766) (lf 6203739358644244) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 55889)) (node (node (lf 41758355) (lf 114716) (lf 41758355) (lf 41758355)) (node (lf 25146780339) (lf 15971283161130) (lf 25146780339) (lf 25146780339)) (node (lf 6165082517612825622) (lf 16241729263666) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 220433))) (node (node (node (lf 18098693) (lf 220075) (lf 18098693) (lf 18098693)) (node (lf 24337795717) (lf 28501387316) (lf 24337795717) (lf 24337795717)) (node (lf 8201198109) (lf 8174062599686152) (lf 8201198109) (lf 8201198109)) (node (lf 6381115388755739682) (lf 12117461196842) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 72205) (lf 17475185946640) (lf 72205) (lf 72205)) (node (lf 31590275755) (lf 29972568076) (lf 31590275755) (lf 31590275755)) (node (lf 31329718921) (lf 7330462833860620) (lf 31329718921) (lf 31329718921)) (lf 62773995)) (node (node (lf 21647138441) (lf 23393754136) (lf 21647138441) (lf 21647138441)) (node (lf 14910510631) (lf 15346766466084) (lf 14910510631) (lf 14910510631)) (node (lf 21274185) (lf 6626913899537428) (lf 21274185) (lf 21274185)) (lf 125557)) (node (node (lf 21649238665) (lf 17483242711070) (lf 21649238665) (lf 21649238665)) (node (lf 15719492117) (lf 28366634034) (lf 15719492117) (lf 15719492117)) (node (lf 111193) (lf 16793901000772) (lf 111193) (lf 111193)) (lf 217375))) (node (node (node (lf 10231303) (lf 13424763366416) (lf 10231303) (lf 10231303)) (node (lf 31052357287) (lf 28502960186) (lf 31052357287) (lf 31052357287)) (node (lf 49636001) (lf 8316449356544008) (lf 49636001) (lf 49636001)) (node (lf 8530729332999330) (lf 7330605104653360) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 14038137640068) (lf 22586347536) (lf 14038137640068) (lf 14038137640068)) (node (lf 8199099917) (lf 14523737596942) (lf 8199099917) (lf 8199099917)) (node (lf 10891856397) (lf 6624851509913614) (lf 10891856397) (lf 10891856397)) (lf 31869737645)) (node (node (lf 7330465535302792) (lf 66662424) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 32123999887) (lf 16383598451748) (lf 32123999887) (lf 32123999887)) (node (lf 15421268400328) (lf 22053682212) (lf 15421268400328) (lf 15421268400328)) (lf 63035)) (node (node (lf 49100427) (lf 15420587284520) (lf 49100427) (lf 49100427)) (node (lf 25414683285) (lf 16385215355964) (lf 25414683285) (lf 25414683285)) (node (lf 38427) (lf 6626366291203108) (lf 38427) (lf 38427)) (lf 207147))) (node (node (node (lf 9808654857) (lf 14044990838828) (lf 9808654857) (lf 9808654857)) (node (lf 14103628297) (lf 17483255294030) (lf 14103628297) (lf 14103628297)) (node (lf 28641168005) (lf 8313701114325004) (lf 28641168005) (lf 28641168005)) (node (lf 62245541) (lf 8390122004863024) (lf 62245541) (lf 62245541))) (node (node (lf 23529857679) (lf 17479749366800) (lf 23529857679) (lf 23529857679)) (node (lf 25412589221) (lf 15346762271764) (lf 25412589221) (lf 25412589221)) (node (lf 31867642573) (lf 8316450161850382) (lf 31867642573) (lf 31867642573)) (lf 17486886575278)) (node (node (lf 28628560531) (lf 45636636) (lf 28628560531) (lf 28628560531)) (node (lf 12866065) (lf 15972892725286) (lf 12866065) (lf 12866065)) (node (lf 6128983214411523092) (lf 13491876431914) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 34290130142)) (node (node (lf 21650812559) (lf 26888671276) (lf 21650812559) (lf 21650812559)) (node (lf 93865) (lf 16797534316612) (lf 93865) (lf 93865)) (node (lf 8811378329097370) (lf 8597240898675748) (lf 8811378329097370) (lf 8811378329097370)) (lf 219451)))) (node (node (node (node (lf 75403) (lf 211285) (lf 75403) (lf 75403)) (node (lf 84643) (lf 27694505006) (lf 84643) (lf 84643)) (node (lf 17205151229098) (lf 6624850704607240) (lf 17205151229098) (lf 17205151229098)) (node (lf 7931769028452512) (lf 12941558052902) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 11279883) (lf 114723) (lf 11279883) (lf 11279883)) (node (lf 61166217) (lf 15348369744904) (lf 61166217) (lf 61166217)) (node (lf 14112033289) (lf 8596275604768780) (lf 14112033289) (lf 14112033289)) (node (lf 31333140680) (lf 8600954971672636) (lf 31333140680) (lf 31333140680))) (node (node (lf 6581131785) (lf 6415121007530008) (lf 6581131785) (lf 6581131785)) (node (lf 6589011495) (lf 29976772656) (lf 6589011495) (lf 6589011495)) (node (lf 32132931215) (lf 8314801699702804) (lf 32132931215) (lf 32132931215)) (lf 53809)) (node (node (lf 48049799) (lf 7189452882466846) (lf 48049799) (lf 48049799)) (node (lf 8527149196461202) (lf 16385210637354) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 126681) (lf 14318926078012) (lf 126681) (lf 126681)) (lf 213273))) (node (node (node (lf 43324037) (lf 203659) (lf 43324037) (lf 43324037)) (node (lf 6345029317903492) (lf 25012237366) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 11122461266434076) (lf 6626087655197704) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 117443) (lf 8597104265027626) (lf 117443) (lf 117443))) (node (node (lf 10346576397) (lf 14038120544272) (lf 10346576397) (lf 10346576397)) (node (lf 8245948290520738) (lf 14525079255052) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 8177644761352328) (lf 12938068391948) (lf 8177644761352328) (lf 8177644761352328)) (lf 65920747)) (node (node (lf 28097979023) (lf 7049676660438040) (lf 28097979023) (lf 28097979023)) (node (lf 8468057615) (lf 15348108648484) (lf 8468057615) (lf 8468057615)) (node (lf 21273105) (lf 8597925945964564) (lf 21273105) (lf 21273105)) (lf 32946899156)) (node (node (lf 42283657) (lf 23397948456) (lf 42283657) (lf 42283657)) (node (lf 49638067) (lf 15971285258290) (lf 49638067) (lf 49638067)) (node (lf 59093717) (lf 16386415975528) (lf 59093717) (lf 59093717)) (lf 202021))) (node (node (node (lf 39657095) (lf 12528862129176) (lf 39657095) (lf 39657095)) (node (lf 8104385361822854) (lf 7262026287585352) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 101059) (lf 8389841758244872) (lf 101059) (lf 101059)) (node (lf 30726757) (lf 6909079831214128) (lf 30726757) (lf 30726757))) (node (node (lf 14041896524420) (lf 6556269740055568) (lf 14041896524420) (lf 14041896524420)) (node (lf 6588484109) (lf 29967809550) (lf 6588484109) (lf 6588484109)) (node (lf 5984022775292528652) (lf 15964430716942) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 31871047852)) (node (node (lf 39660179) (lf 11979749609500) (lf 39660179) (lf 39660179)) (node (lf 16378903745678) (lf 14522670142502) (lf 16378903745678) (lf 16378903745678)) (node (lf 15421267873936) (lf 16239850215460) (lf 15421267873936) (lf 15421267873936)) (lf 65922747)) (node (node (lf 9998687764228108) (lf 28498241576) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8597930391455892) (lf 31197024318) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 113355) (lf 8385584908751908) (lf 113355) (lf 113355)) (lf 203057))) (node (node (node (lf 20573393543) (lf 51207214) (lf 20573393543) (lf 20573393543)) (node (lf 22726658697) (lf 66693204) (lf 22726658697) (lf 22726658697)) (node (lf 30791797381) (lf 12116139466764) (lf 30791797381) (lf 30791797381)) (node (lf 8601235784829092) (lf 8175717504284722) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 23529856647) (lf 26881331216) (lf 23529856647) (lf 23529856647)) (node (lf 31859235499) (lf 14525081352212) (lf 31859235499) (lf 31859235499)) (node (lf 29715958413) (lf 11428946791444) (lf 29715958413) (lf 29715958413)) (lf 56941)) (node (node (lf 12389946041476) (lf 47212572) (lf 12389946041476) (lf 12389946041476)) (node (lf 46489257) (lf 16385209588774) (lf 46489257) (lf 46489257)) (node (lf 8600134121530564) (lf 16790411339818) (lf 8600134121530564) (lf 8600134121530564)) (lf 203659)) (node (node (lf 15277240431758) (lf 27425544236) (lf 15277240431758) (lf 15277240431758)) (node (lf 86681) (lf 16386429344872) (lf 86681) (lf 86681)) (node (lf 24422941) (lf 8316453114640420) (lf 24422941) (lf 24422941)) (lf 207165)))) (node (node (node (node (lf 99987) (lf 221525) (lf 99987) (lf 99987)) (node (lf 84517) (lf 34150112302) (lf 84517) (lf 84517)) (node (lf 17205014647962) (lf 12940772145160) (lf 17205014647962) (lf 17205014647962)) (node (lf 54885) (lf 8386822127777830) (lf 54885) (lf 54885))) (node (node (lf 44898955) (lf 130243) (lf 44898955) (lf 44898955)) (node (lf 5370334616419582986) (lf 14526151952392) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 5912387943877872648) (lf 6204150601765900) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31333126312) (lf 8390124689217604) (lf 31333126312) (lf 31333126312))) (node (node (lf 9575649051678728) (lf 22588444696) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 8468586023) (lf 25274924604) (lf 8468586023) (lf 8468586023)) (node (lf 7825252091006094) (lf 8315214016566292) (lf 7825252091006094) (lf 7825252091006094)) (lf 30729779)) (node (node (lf 19253271211028) (lf 24200636446) (lf 19253271211028) (lf 19253271211028)) (node (lf 8201201189) (lf 15349722413104) (lf 8201201189) (lf 8201201189)) (node (lf 108183) (lf 26348652606) (lf 108183) (lf 108183)) (lf 212253))) (node (node (node (lf 51714693) (lf 211325) (lf 51714693) (lf 51714693)) (node (lf 8034429470852228) (lf 17482175256630) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 49638061) (lf 8315212405953544) (lf 49638061) (lf 49638061)) (node (lf 118467) (lf 8175716430542890) (lf 118467) (lf 118467))) (node (node (lf 23257750155) (lf 6132957760207888) (lf 23257750155) (lf 23257750155)) (node (lf 88621) (lf 14519711049742) (lf 88621) (lf 88621)) (node (lf 20748875) (lf 8316449893414924) (lf 20748875) (lf 20748875)) (lf 61707947)) (node (node (lf 23798817421) (lf 26883428376) (lf 23798817421) (lf 23798817421)) (node (lf 23802500775) (lf 28362964004) (lf 23802500775) (lf 23802500775)) (node (lf 28105874065) (lf 8600949602963476) (lf 28105874065) (lf 28105874065)) (lf 32943220916)) (node (node (lf 7610840062175368) (lf 24471694376) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 25414690469) (lf 28369255484) (lf 25414690469) (lf 25414690469)) (node (lf 59093657) (lf 6203878945082404) (lf 59093657) (lf 59093657)) (lf 197927))) (node (node (node (lf 52252295) (lf 28505319452) (lf 52252295) (lf 52252295)) (node (lf 6587436581) (lf 17483253721160) (lf 6587436581) (lf 6587436581)) (node (lf 11428729413) (lf 5780013988191244) (lf 11428729413) (lf 11428729413)) (node (lf 30722597) (lf 8386823469955120) (lf 30722597) (lf 30722597))) (node (node (lf 10615529999) (lf 17478138747920) (lf 10615529999) (lf 10615529999)) (node (lf 14642600461) (lf 16247764342798) (lf 14642600461) (lf 14642600461)) (node (lf 5984586550283110412) (lf 8385307078052878) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 29138479)) (node (node (lf 7400970914441363) (lf 44060700) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 6589012521) (lf 15348377609254) (lf 6589012521) (lf 6589012521)) (node (lf 108227) (lf 22322117670) (lf 108227) (lf 108227)) (lf 59965)) (node (node (lf 9998691925764108) (lf 66670632) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 10915272581729302) (lf 32002333758) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 128735) (lf 12116655890468) (lf 128735) (lf 128735)) (lf 202035))) (node (node (node (lf 27022135941) (lf 47269428) (lf 27022135941) (lf 27022135941)) (node (lf 31319216807) (lf 15343537888264) (lf 31319216807) (lf 31319216807)) (node (lf 8036632260609156) (lf 13490529011724) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62771943) (lf 14318905097276) (lf 62771943) (lf 62771943))) (node (node (lf 7258857692533894) (lf 28491950096) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 31856089741) (lf 15971277393940) (lf 31856089741) (lf 31856089741)) (node (lf 7754883078391948) (lf 12940775290900) (lf 7754883078391948) (lf 7754883078391948)) (lf 29151825)) (node (node (lf 14592728181380) (lf 14593515615260) (lf 14592728181380) (lf 14592728181380)) (node (lf 46486161) (lf 15348110221354) (lf 46486161) (lf 46486161)) (node (lf 8600133718083732) (lf 13492681738288) (lf 8600133718083732) (lf 8600133718083732)) (lf 222127)) (node (node (lf 42286745) (lf 58808364) (lf 42286745) (lf 42286745)) (node (lf 8471737899) (lf 16386969361516) (lf 8471737899) (lf 8471737899)) (node (lf 59095765) (lf 8319476771639332) (lf 59095765) (lf 59095765)) (lf 202053))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b65fb305983b57ebd3f62a093dd7bac2d67ba4fcf0b583b11efcf5a3f387bd3bdc00a4168ef57eaccc6327433f0c0833d7c2c0d20d15ed33079ed1756cc122249d5961ecb520df58673cf8f153c7cff63c7524762b98661319879407d0924074b1303480da491434b10d9f090cdc34a2c483352bbcaba2bb5fa70598a5a0905edf2ae9edd23ac8ea0235fa331f80417dbcb667db4fa341a8fa17e7c2ce0ec5d9f2fe82ca7d99f260cf4f332fd81663cc9d9e0eb5f9b0e1884a0b283b17e5c9822f75f933059ed1784cbee0b383027bd4f933e49e121b85f8f2ec8bb620c5f073089f057dfcc167df5f8b28b82057c3cbb62e99f0d03dc0f603b80417e1cc3609b88a53f2c38a1eec7ba2028fca3f5d0823f55f832ac88be2b55f7f2df8c317decdc27dc5f77241904342490422c75f733a18e8a327502741a90257dbc2ce0cf5f5b05999053b5cc223aa9f5a3b55d771c29d757dacd0a34d5f670b288660ec5f6303583397d7ccd211c5d633089d617d6cb462d59d617a4caba7a44f633fd8f617d5cc022a58c2d3f3d0723f35f5341c8f317d3ce667bd5f4b30783ea2f68ed57d1cea63a88c9d7d0c02e06a5f3f19a9cbd3b8cc1e3aa8ee12bdcaba3018af57cecaba2bd4aef2338aed7cdc98227f5f333318da57cbcaba2bb5f2b0ec9f273cf8f2d7c8c3820c09ee20f2411f75e833d046c11a003811d7c7cdc23728c9d7c6c2ce7bacab27ba5f173328e797c4cc227c3c32a0fa43e70e481c60f95ef72d98ab27bd5f0b35a85717c1c32a7585f030e28e9e304830a1c2888a2028fd64208f560f25eff24289717bec70a1da500b40c9082402503741c90357bdcade0cf9ef340c90823cb5eef3078ed57bacade40d90723d083b17b9c1ba0914f3f4208f3d7b8c3b23d4cf524248f3936dcc1636d444f018844d7b7cc062338af17b6cd1e3468b597b5cd763755ed33aa9ecf3a38ed5794c4323479e517b2c07606a5ec73428d317b0c13e0665ebf3cd8f653e1cce23e15ebb3318d317adc57e3695eb33358da57abccca34c5eab35a813e17c857506bde123da41530548bdd069c1a600481ad283cd1635d8a0e12d5ea73318d0a13f8d317a8cce239c5e9f35786217a6cd5219a812e15150671a28d0a13f9e153fad0663fa5e9704b865a1515e932ff8af57a0c14a7a05e8f22a89a623249cf2f7814227381a97a2cf8e3d95e8710e877a392872d400d05a4005e831a0857179fccc63685e7b3df8f6579dcc6a3218db179cc9d227d8bdd79bc0760bb5e6b1758575244c9120105e6722a8ad22315e630e99e59797c41e32f875a1125e5b049821a05c5e572dc8b59794c0be12c5e4f3578da5792c39e0e68041791c4261ff9de5752cf963bb9d49790cc863754ee73b9800978fc21a1b85e3b0e6883178dccde3695e330e9886d78bc8aa32e8ad223249eb10b80821e7847d272c9ea2728bdd3edc7861804f3741d8fb53bfcefe3cd5e2b2f48a05789cfbe41b8f95786de1a3ed40b702d8b59240c8ae2405e2333f8d35787ccfe34c5e1b41d8fe1180c42e01e860211b5e1702c84ad784d07a3ea5e0f12984aa0088c7615e5e0b339842e1e584713dfd0763df5e0710b808a33a84793e1caea39f4eef3bb8f85780cd6a3695dff22c80b628d8d122465dfb353854177dcda2359cd623598bdd77cc02e156873177bc42e3398e4a11f80161cb5deb3e0907a3e45ddf139842e19f9dea11d8c623199ddd77ac00e00484ae31d85713f0c2a61c34ef33bc8fc1779c3a604a859e21b853e3e38fe1778c8ae0228cea23e4f2722b808a33a88fd3becefa3c94f8f41d8f8d3eecf8241e8fb9777c4ae283c02215c4a032838bae2804f0f4168f0d776cf063ffd06e3ff5dd710b808a33a84753dbd06e3db5dd332d805a1145dcf35f815615d4db72ff8b6e30b4daf36b8c6636d5d4b109809e196848952bcf12479d0923d4420b3338d2d081c2060088209478d1e629c8a6a47851e752b91e229591e552bca6e29994ad751dd4a7515dcb4708e6647f5d4b7528dee7505d477529d4547dd1c249880d651351e347d8a5e4785dc74da8d264f75d4b3848dfa7525dc30558bdd76fc14a35a857976ecd163578de5350cc162de8a9a30b4d3f3508c6234f585f13384be6175db704f85d60665db31a68eb335d8dd93a5ddae3744e4f2d68bde3938c9e3a98e953abceb23ab8c9d25dc392010496b25d8b2a25a5daf35c8d6e2f75dab4209031769cbee2b683ae768d036767d0723d05d9b2de8c162a09d922eb8c29765cc1a242898229d8a3d764c90a3058a8228f5d8f3aa8ed9762cc162a38c0230a5d871fb9325760ceaa3958731378cd7615e4ddf3788c763775d7f0d19d7b3d490923ca5d770e1884a202482f206815215d482b20b8bda20a5d731bf86f211d801215c5d6f0c7838e0fd5d6b1a884b5759ccca34b5d630e583e9757c3060b48341440d10243f8c9d37fcdfe37c9d25756c30a0f2414304e81422f75d570ad872d754c41e1135d4f01d819d) (ReplayFast.packedGroup 6 0x84cd0863b2612f2fa8e667d39ef684ac3024d0612704b863614f61231cf9ab1847c75a6a5611b6c5874e6a6611717c8349844c54e20d60ef1bd86257bec55e3275e0f2139ef9668d2627839441608c3862fe885a0ed4fdf62e982208b99a13d2e0ee25842ff3d28fdd0bdc2fe00582f5830cef63dd9d517d3c3067d35faf4fe92d27eb93fd813ceea3ce603f2d8a0017ebd24e10184164cc8b660b38bee0e0830246a9fae76293de035a04e0ce9f2b3af9f297ebd1aa0c083822fb8dae06993ee0598a6e362a03e8309fae663610f01e8199842c6ce091610735d869a15c610335a9e3583fcbae30a60fb7d4833983dc13e15c60f302a9fe983bc07224060eb3738edd0f4c89206d83d1839c88e0f360e301e847d837ccd6836cd5e32760d73a38dc63fc60d33aa8831833c6a2376606b06ea06a28860cb06e83c53fcdf467bb4f7b3fc8f79831c8be0b59075830ca6e25f81ba0f18f563d7900640989b637b8a2182fc91a2d65fff2b59ffe26f60bb22f98fd82dce9e3ba60b339da0af39982d682ac86669b60a73ce91e6407a07381c83c57e9dfa637d89b5759ccca759a0a331e8e71261c9862824e473918e71827c136066609b2428a39825c69e3ac60932cb8b560df608f01f88f5822c07e33888fd821c90679a60830fda07f07a81ee010501b02c901981ec90675a607733a890181ccb1a287445f117804181bc88a0e283c981acb9e0f160672428aa5774cb6e77460633cf83ad817cb4e292605b01f88f9815c30206e833a7d4a019814cb560fa604f7c68add812cb7a30c60472fa82d23998add810cbd22825d6b06e9d6980fcb6a22f82ce8008b9e41d603b043a03700982ed80cceaa7bb602f01c8066280602b01d8199809c3960fd602300b82ed807cc7a39b500b4028ad5806cf5a4089d6928cddae28c898d805c90a28f601326189fd803c07223d43230cb8321802c3020e083c5801d1e60f1600322f8ada26a9fff40590397f5cbe622f9fd62b65ffb0c780417fdc8be6d64e7f2608a3939dce7e31a8e757fbdebe1c55f873a39eed7d9cb7a30a5f2333388f9286cdea2865f1b7bc83397bacbfe2db8c297a5cd7615d5e8f0228cea11f5e6b25f8a19791cc0230a5e0f0c19f6d77edf527db5df333388f1779c00a3c15dd32ff8c31769c06a01c8af10c8c3220105d7326a8a1a407901175acc0e7fb5d5f3059f85617cbee7ba50933049f21420cbee7c6507b1099de541dcab276950731be9d7141bcbfa7d9506b18c9e45418cb66757444f330844d417c436783505b10d9e69415c4227a54cb332c9e8d283c4362835053132985d413c03277c4fc310a8fc1412c42677e50471079dd10f3cc120f3501b10c9d691c5c42a1c5471310a87111c6c42a1c6470f10a870d122c422122448f108848d121c4221214547109854514fc42614f454b1098549150c42615048c322a88c1231c8aa23148cb22a88c9112c41e11244531078451287cc0e2874adf2ac8add2b5cab22b543d730483d50f1cc120f143d330483d1289cc0e2894a1b3038a19288cc0e288444710784453c8d05e3c84f4b4178f49002d06e0024f6b41e8f69405d06a4064f1b41a8f191f1d0721f14fc741c8fc52c7d0822c7500742090153bad0923ba42ab42482a93f4d0923f44ff33fc90053c0d05a3c04ee741d8ee5317d0623174ba34158ba13c8d0522e84eeb4128ba12c7d04e2e847c74118b1d0aacf220aa400b3ba80090f2c30a30483c90aec77a39282ba1f1872d2bbcb723018aed7d5cc167d55e2f0179e2d7a6c4267a65e8310d9e81785c4327855dbf10d9dbd77bc78277b5db33459db1763cc1e7635d8310e9d81378c436378447f10b847d11ec42e11e48f322b88f123fc8ae23f4e5b2b08e5920bc43620b42bf2b182bd11cc42e11c447710b847511bc42e11b44b310c84b112dc43212d456b10d856930dcc1630d4c333058c3130bcc1630b4c2b3058c2912bc43212b44ab10c84a9129c4321294aff2ae8afd2bccaba2bc4afb2ae8af9263c8b626348f722b88f5753c13a75348fb22b88f928fcc1a28f4c3b3058c39246c8b2246457b10d857915bc43615b457710d857515cc43615c4a433068a4128ecc1a28e4a473068a45292cc1a2924ed33078ed13b6cc1e3b6473310e87311cdc43a1cd472f10e872d1c9c43a1c9472b10e8729755c43a75543f330883f10facc220fa43ef30883ed3b7cc1e3b74a8f2de8a8d7aac4367aa506710c9065773c4367735ddf1749ddd762cb7a7625d6f3089d6d0fdcc220fd5ff32438b597fbc3c62e78a1d7fac0660425fe731e8d317f8cc1a2428b597f7cfd63d543e730883e52a3cc163008a8e30b5fdb2fe838621683b140cd0324208f2e0cd5fd33999fd17f5d00a24d41d307181d20105fd32fe88667ba5fcf7ca83357f2c9827f1cc0229e89f97f0cc120c083c97d7c42e7d75fbf1209c15403ca7e27e4ff741c900d3d3cff63d34fbf41b8fbd7eecf427d483357b3cc227b35fb706380412b6cab2)) (q (ReplayFast.packedGroup 6 0x166991988ac5a688a625f65f9bee1659c81896e25a16785c26ea625b65285926496257095828628f625300380260bc624f0a388a5892c4c61339bb9051c3da05181f9891c35e042501b337901a11d624301ba23f337847588ec3fe0fa62371a684a988cca7a30a51d7339847145ad16a05b816247552fb63a8592639516b45a816a4be622f6f9997616b9cb188ac5ca6e7622701e846d888c3421fc621f512888a4cf621b3578cde406847d885c14280a5bb36ec9c0e1639bcd884c686883cd7615b620b1349b7d728c51211b5bdb51894a21c294896e6db9a8829ca21609bd9882c58e1669bb5715c02e0be5b9b71c9c5616c9b99881c14286c8199880e1aa0788dd987fccde11c501b006801e7dc4b932fd816e0ee43bf34590190eac3aa2e483bd87ec96214b896587dceda3b78e8a7d161f301fa1ef04d819d87ac13e067619b10c842e14c61830208afd818c0820228af1801cc720068c960bb8e727ce4b973198dd926bc4b63a28d163b443470d1a1990f4c86a0ed43470d087ee1f987de2ff8b6e87a84061059eea293926251092ee4cf9ef647083820d19d8a2a089ae515945a22e81ba2bc83c60b0a0610d1d1c24cf926251391f62da83468608f2a51291e640783d281e940a51aa1ee51649af0e08a4e7628a82515945a0598bf625f89ae06ea0064044a1f3d790263d68c1206e89061f18b9628761ef3739d8d818cf560598bf681861eb7748341392cb6e2ffa1d63929d5687661e73358e71021df2e0219f39878c89a30c4e571ca8e563949eed877c39610661db39c8ce22bc61d77ce9f2e0ad808702182ed874cbb22ed8835873c54e18561c32aaa1be2a95447216944586fcb727b761b710081d186cc07601f8af1074c31e074619f3318531074c1d225dc31e0fc83ee0c98975850df723b741d707281d6010508b01ea1410d0d08a0d0a19b1f9946185ec13608061777d19f7b7bb9f7a3b6613f10088a584bcbd227e612b0e583ed848cb322d4896d076c9160768a3d7d3df4e85e874a1d09a997d3d9fa6c587566a55f032139f010c7c38e0c783e9422d08a0d0931d69dcf7a230508b0d087ee1f79a76422948a53a8bee7d3508b1f987ee422929269d8e768488e662269a11848d29269da1b182aca2e2a959a3019819d0d0d08a1fb87e61f78342228889a66860030b59a6d7fec2d285d5f2b153882977ccbd23b65a4f0e6872d668c4161019df2498945e4bb99a24cf91c27bd8bee0b38f2a3cb83824798f3e0f183ae06e821e059821a516945629e9a4d77cc4161019df17bdc30684a5df369d8e7677c9ef682a92917bde13e851a12e4d691fe2fe88660e09a4a7f3822e8705df369d931a84b920d69dda764c69a7b0b4920d69dc2ca0b59291418ce561cb49230c99ff90d0c7de1f987ee422a1b677c931a4bb92f6399931a4bb82d22d9834245da18e865930e4c28be6848902e40f901e3bf90622489a762938a8a7f58a1a4c45a7769e8e7669d4923865930a241892286693110d0c3064c692ee0b48b667bd930a03583423ca8f2e4079daa2b7a1222f88b8a4c38c362938a7a4c4890628781ba7ca5ef74c692ee0b49ef57cad32286992a977cc7e61fb908a86d9f2a77c82ce8675a7722f893269d4a1b29a897e286a00177cdf2a1f987ee4229df286d619b2a29a7977cddf25175f2b1f987ee422a1b686f945e0b29f2a2a3a18e52e91fe035a19a60a8e2e14999f57cac7de1f987ee422a1b686f94860c1945e0b294ce2fd9f2a47f816663281a61bd99f6870935a86994ed872c87622961c30e083ae3ce8f424799f520f182220cd5f2b2fda1c20b28a9a52e8b6a53ba1a67ca9359871c1de0fb61c30b28c3630e8bb62cc8b5e7ca83ea4d661bf1f987ee422a1b62fb8b660b38e667ca933e8699469863cc028635f2b0e09f2a0cf61bb05998c9047c2ce2d9838204761b74a49262399920e49892920b5a19d86cce7682ace6682a61af2a28c3569ece7669e5ef78128be27bd61ab07783f1869e05230c9f4b2cb8b327d261a30c0838276760532ed8bb28149eed77cc2ca8675a7769d9df269f619f39d9a117ddcc0e7dd619b682852e60a61972de8a9a30e61932cb9eed863ca9630d618b07d83ed861c70a222884e73961834cf926285191f675fa06d85fce6669c5fff2f988be7ff617b67f873e67a508b1fb87e60bd4f233c8908985dcbea7bd411f0c2811e0f26057241a05585cc20e2a281f985bcf6e3c1616b3629479859cb3230c59bf192864e18f99bd856e15a85aa16671685c264f616b16085ae16a9941859c5921659955856e15a6ee99161679b95856e15a64485b66e7616316085b216a9c81857c5921669cb9856c58a1619919855c082854cce611f614f0c0811e7f0614b2f9897e7f58e128006057035a055851c30a0c19225848cbe62b7494325489422d64d033418d022d6611f1098582113611b848a11a1d1a11d850ccde182847d848db3a8489b2184fd26a84b948584ec8be2b661370048571) (ReplayFast.packedGroup 6 0x1fa87d621f820e35684ba2f08b4a59e96c64e0c42e11887721e480aa0af84b256585521284ba74ee817e1f5820e35684ba2e996164e086a61ab80aa57dcd1612c538317885f25aa8ec65a64ba7356817e4ee9572133820e57d8ba64e0869a38096a142ec04e7984ba7083855210d817e2f08b4a2e98b2611887721e485e67ce82be5b990ba8b455f71fa87d621f820e35684ba1ce8bc22d2861210b84621dc87920af9596577956241a96b1565c0aa12c810a34584a207286ad55cc87e1ce96925e397ae1e497ea58085e618295714eec17e21f8d5a13693ba356887e1f5843e136959612f817e12e95863af96f5565c4ba5fd95865e3417f1f5887e35684ba1e5817e5cf97f659e9586565417f1e587ea1f5887e0838d5a05f95f612e8c16308841a09c828e0978612189960a4e0869a38d8e0a5f8560b561a2dd57dc4ba58784be1369622561964d05fc79a2d28bc21de82be1e587ea1f58bbe21f820e8448d5a1ce9736579974212e87fa05f95865ad87b651b417f59b805a12e857e4e0974610c8caa05f845255a8f720e9957b3fa886d55cd72241a957155dc5e68b286a942fc95a04450bb5828ba62ee88ae28290be601957a5f789a60e990b942fc8ae3b195765f483a62b490bd571e16e11444a331f84a201055b759b9526137974505fc06602a810a12c817e7e855a759e8ebe5aa559b34284b1565c4da5e3558f7a28451561cd0a546c0aa12c55133538545083c87e08354ff38f82a67fb8451504c4e2544533b0148451379cd1612a464f3c38fed083cd5a12e8de6504820e19394fe5658b264ca96de34f8cca1e69eba31d8c7a3689ede39b464f3568de650494fe3068c1e3778bc22ef87d6546864e56399be12f933a561877220c551b3068c1e37796ce56697bd193cd5a379941253f8c1a3078dde1938d5a379941253f87d62f08bbe4ce951a20d420f504973e37995a61f5820d56bc0b2129420f3568bc22ef978256b933a20c883615687728ac820e50655af18f86325b1a2b25c2464f18f864e5bb559b191a2f5565d3821e5932953fc4ba53f959656654ff12e95ae53f95b634295bf1f584a953fc4ba13894fe1f5a2e956bc4ba565c0b21f584a5546c14a083a2c2506543350696b654984c259b541b50684be1329511506d51a135965d504cde63068c1e3088dde8bd86fa08195a65718ec256f85da565866656b4de7379941250697823798c1a30795f65c4866a19697be5b39dba50c55f75e085da50ccec25ed541b3798c1a307941a19d8662377979e5cb85da3b097fd506cde6504c6fa50c4de72f08bbe5d488368be8de65049741379d7528be8bc22ef883637994131f5933b3078c224ce941a5044de7356978237996ce12f96821e59761379d7525c49782356857e37997be7a68f963ef95f65d8cebe5f155f712e873a1e596821e6877a13684d657d97628bb82a620087b21c34de75e08d5a3068c1e3799dba5ed8ec61e597c58bee2fa19286365c462fb5d086625bf575306c8d5a8b08de65d4a2f73078c1650f57f759e973e12f96c55b9d6e63b196f55fad7ea3b197f58bcc0aa12b62ef12a84a634280aa55162eb02a84a58b8c80241e62c3179a2c15e9cd0a12b57575d597a63ae97958b0e2c25e58eba1e597a58b0c7965d5cec23af98055b7cec25d3532b4ca973d4eed78e3af97f5379d3ba185a2c237993814eecc1a307a2ca76e93834e093ba59784da5b753bb13384be5a4538359b974613196b54cacebe5d54d5b1f98d59038c21602580e13c8d32a2249381356cc1e30593b9355cd563568f223b241af06b9e3d8b7e2ca1ac57535d4a2de193a2e18b7e2de5d0575357197be192975185be16e05c62e700a8c9d8acc6968ac62c7026a2c58b8c62a19d8672566a2b25ad62df18a865219195ae8ac96cd8b6cd1612b56173068c2204d9615083cc1a30880a208362d73548545585c24e58562d302a8041506c88a50662cf1f684b58b2ccfe3068c1e3578dd18b1ccfa12254333068c1e30891bf4ce943206e91bd366cd9a3274de73068c1e35d8d1637962c33068c1e35d8cfe37962bf0528de1585c0a207f560b5858ec658262bb3459e158adc05211162b33068c2205280b2083617f0b5a17d8abc14a1a585718aac5828a9c04a75462a302f80b228f629f35a85da7a060cf3578d1628ba0cd8a6c05275462971a785718a4c12a18b85458a3cb7e1039f55871c40287161ef019824e87b628b3578da18a1c8e227e62832538cce01c88fd7ffcb627ff627f02c89ad89ec32a10083f189dd9566ee85ca72e627315b857a04f86256dbcd6a33785e636a5b0f6dd9b0e3869b6d882c68615c586b1cd87ad614d86a13684ce138985161ae20a13784c661a620b882985589bdbce170996989ac0160675c677199c7e6fa858272d5c67719858616a9ba5719dbc61649c65899cd7683d62638989bea65e85ae72d6263898996216a9921898c5c216d9bc56b1d8466b184c26aa625f28f8dd988ae25e88a9942))) (q (q (ReplayFast.packedGroup 6 0x1f684ad7cac87a7ca616f86c819d023c8de769a1b2818808d821ca5282152772389595453ce762f48bb239188e233589f9126ce8e126514b4528a6629c9275452d14a297914d859c3025ac5ea32bc9ea27ce615f2059b19829c1ba25fa0a60ed5ff3153a1d13a4ce927fc48f333688f1855ceee3c1613b3649905845cb7a7fb5d0f74389a665d610b2ce8ed182dcc623765e932db9e91242cb7a2428a8225960a3119861581dc1fe1a9491322c89115cdcf120914f4b2a0890a2de8f4a5cd60673368cc6258604752b82417fecb1e3d55fef2a08c297f5ccc634b5fc73a28ed17f0d0022315e6b14d86112c5c97e4078eea2c59e697eccc723258e717e8cc628285f2331b8c9239c5eff7b684b16e2cc626e25edf31c8c8234c5ebf04d92397a6c5da36b523b02881f9454d23a03691517a2c08a81d5e631e49e570208479786c95a34f5dc302097d176ecb267cb5d730ad873173ec4a612a80ba7b648fb2529da623e5cf335a857526fc42e10d861126cc9b22e289bd728d78230c5c8b2519f21126c49a1f45c730ad87761cb5c4f0ad8831708c1b61b38241700ccde11e5bb335a8da16e3ccc634b9b8b31d8da1692cc663218e7167ed7e287959bf028810962bcc663218e6d61ede1a21b58731b59cd1496c302832515745586ce49658533a38edd601c5fe36b57ff2c98bdd5fecc1e773813e2f78ea615d57eb3358cda2bf57e331a8c8636856df30496dd5f7cd6a15b57d3337847d5f1c55a20d57bf3398479245c9162924a33306890a28c57b705286b15ebc88e2d2578f25ba06625a57832cba0315d8c90a073575702a81115d4cce639c574f20a87c21aa574b2908a4a2428aad5d1cc1e3aa9dc220d574314e880d5cdcb7a2a09efd5cbdbca5a09c695c8d74a5f98e025fe57135c49c8a73e880274157135c49c821fe9c715c4c8061ff9cf1128deba33184a15c2dbb25c285b21609c995c2dce21669c6d5bfd96a2b498d55bdc30e0af56ef72b9cc22b49a495b9cb2a61e500b0288066044493740289355b7c38a82d40f30c580f20df56cf0fb83f22eda1655b1ce8e3a1872d5afc32a0fc56b72f9a1395acce667fe56ab2fd9fb141cc43641c56a3162a2915a6c06a8915693135a2a95a0c5828574ab721da1110aacab60aa550b13e950959eccfe7ae566f345a235599cc0288c565f0c4a239594cd76882564f01b9ca132cc40286a444f2d9a045107c41e11340570158cb1283c69a28356030c49601556cb6e5565623101a1a5585c7aa855560b1049dd1580c3fe7584a332ae9e55053cbde0538a31579c97e75c55df035a10956dcc7e31b8d31437cd8a36390dd569c8ae22d9fc5565cb6e2ff9f2d55cc8b632288b231f8a8a5658a3d041c8ae22c8c7e31b8b7a2a68962259810634c524755c924613484de6e342e722b8c9231b8b762bc9f2e0b98e71565c1e63758a39144c51211d557362b9c4e1309c01414d85255c90526e284d661c558710fa22a171a2590c6ce8e0c655770408b822595573614988a6f184c2708431b0c68b5955ad82a13099e9558d9fa1d399e9416d13a327498b04f9059073c1ce2628a3d286c9062fd8b6a22f82ce2b69fd640b901e286555b2ff8af1553c87a1538466184554700382ed420cb66420553733f8d6e327552f0528d768a5541b54b941a5c285aa599541b161941954bd73e59b85925bf51df7aa86ad473d1de22291cd549c13e8454d833608c9d548debe1c6550b09da0f153dc0aa04253bb4ee95b5506c58259e53db01ea23d4e0ccd24cec07a11d532b587965216c962d396de8a8ad4e3b34284a9356ce3e1c64ba713685ae4da4b4b0e29fc12d1ccd214885f301b8475142c50a56144a331d8da9083c9a64f641cb32f933905fc20e1b98d5a12e817e0728796128941a4ee8d0a7ab44a3072879a2d28bc21de82be1e5817e1f5887e0838d5a12e873a549966e56d973657984c233296b634284b202c800e10c82a659b973e15f97421fe84a25418e3a1c68f363d98fe2411886e5d383a617c44a3185a2ca1ab41cb21f932a05f887e35684ba55181ca5428625072d54605f87d621f820e35684ba2f08bbe2d18b4a10b846211987721e48e5a0af81ca54d84ca13896c65e39506342952218741cb2f0954621f87922d287720af8b462ef8e5a119846210b843e05f87ea1f5820e18a8d5a12e873a3058c2253d95061879522342938212881ca55c841a2e9552312e84b200a80b23278d5e1ab55071558552128955953dd4f6179954e13296e553dd56213294f6548952e8b89505558d6b255896be8b895dd551d54621f9755556e2e612c554f5568ec6553554705f8d5a12e860a542d41a4ee94133429eb94eed3ba55184d65a453bb13694112e9c4e254245f317c956905fc17e2e9887e4ca4ba705f87d621f820e35684ba4ee8ba6561975655d95a54e0c4320838bc22ee8b4a118877218282be05684a12e9d3ba05f87ea1f5820e35684ba2f08b4a55c84ce5658ba65a093825b35597) (ReplayFast.packedGroup 6 0x3cf9b55826cb7a2a0a0fe8264f7b3de841d860e4025ad408b022a181902df122f69ecd5afc1de5af4a272418a62289640737d8e1a5fb4adb0b38ad9900d02e407a0858ffc4167745da707781d286c9da60a563272fba3257eec2ca7ee83a9817cdce77cddf28175fef2ff8b6e7fb63fb008819d0ebcbee0b383ad8efc3968ef63f7103a3b5829c3820598a5a82963f33738ed90f4c1620f45fdf077a1292d2c3022d248577f7885577eddfa3d061f3276a1f18fbca2e3775e573399e558fac3963aa88358f9c1f63b48bd22f68a4a2d483f58f8c0b21a584a5054ddce35a815215d63df2a98aee2aa63db0b09e9150bd42e51263d75168dbe50263d339994cd8f3d33e8f2ce664d662cb63b821660e431b3078319385ce166a455c71728cb65715d7f1699b9562bcc628b24e176b3859663b4a2b62b9eb1263ddae28a898d37fce1637f9d1637a9d19385dd1e74a8e1674c568375fa1625a09c5975fdbba6fb858e6e74b4b0348b6675f8b495f1c04279297c58f1cc1e3a38b5a2f29eed3f3cbee3f363c3299a0690ddc50656643570dd83562d645270d9806a149826266f63bf10183ed8eec06a0be5e6b0e1885a608880e0579e697f1cde67f184a9752c88e5eb9fde5d0c3862149741215ce9e2159741202ce9e2168386202552302f84ad061c1860658041415dd4a415527b30f8c52548845147ad7ea2bf9f3a27c8b72816519b1a58d0a7854d832af8ac22f18bca3605153454919a03780d247a5153454927923fccce23f63b72df8c39697ccb60169a5e68962333319eb57f0cc8636949432508d3d73dc74a1d49ab16f7db766c987fa2019ad56f4cf963db8fbe88c5b771fe88026b65b6779484b202e8b59697cf762b49fc1689c7624115a230e087bd46cc22a28591b11d7c75e3818e1e6dd475f6d98dee6d8475b008801204447476bd84be6ae473f1d19cf6697875a1cf9a651d1c7461d79bf61d49bd11d7c7421d79bdd1d1da22689874668c5a5f73d9a5e1d39a6d73dc7621d5874a73d625b0088012042622b896a22989fd36a89f9586896e25a17385a264463b32548d3d8ebce3e1c563ab008801212b855211d63a72f683f57d9ca9a7d963a3028a179873c4127df50330b49032113601340791e60e0a1cd7f8c1022e08c06233a1be2a49fe225982de2448182804639f243896d8e6c03600781a18e5ccca39c6393009802e080633b004a33903cc00e00982fa03c638f0ac83a1800ce66800633b052a339520d4825269f0251653bb73e84aa34293b98e2db8a7ae896d8e1c14a15e63831b29c198dfc06e11eccd211e456b05285698decac62ae82f98ddc3120ff83f189fe22a1889369795c7aa79562770db8109646e27664657b715b97b615d49af26ba27e0c983f5023cb720234d7b35e85758dccb76876cc068768af58dbc04e0e981718dac7965ef629b136a299027c09e19084898d9c0aa13b811589de36689d85aa16b997d89de36665985c289d636717185ca16c9955646e3666469916173a275646c5ba64663676f2992616d9bed6a8dab267a8ad26a8636335e856d8d7c2ca424607340791e681c635b0ac82ed7e9caba2b08e79577ca72577500725f8a5a06e8bf605983820f18a223d58f5e4018f1a7e9635704b853d8d4c5e65f4634f1c9872a0098c7a12d4d7f35f85718d2c2ce85363470699f598d0c2ce42462073a3a0e981ad01e479a0692c6c1ba479901e3b78dba2c656b72d896b5402c24e40240f32e080f1541c4325414d573538d55880caba881600700ea005852c4028804a5f297a149287ca622875d9f0c19d9d81eca6281e60c72d8a0c53fcce8e3fc5d5f1059d5d286ca5628662e78b989fd817e05e3b7633f034938550bce665274f6306e81b650b4a2306e8f62288633b1879c02184591b16f9919466d19a035938d88ee15288e847d8cdd19e0359391290cdce290491726089155d8c02a00d88b207e8a3d36accde1158da92a1ca865d863332828a022608aa9290c1e629f89822905f973069f95239c8e62bc632f0468d3e4144a3b27989d228e606b06e8b1b81a8b1a289632b06d95dd839c38a8394a772608a7682661cf25fa07306ea071839c1b683946eb1baa1cd8c9c2ce2b76323006803a0bb4fa37ce8afe2dc9de119ecfa219e490333689018c7c59a6b5631b02082f98c5c5ca6c26303020846d7f8cb820b8808d0adce8e2b182b20ad9fe28c0631310e84321f4630f1f683bd8c2c4ca8b1449b0cb84998c1c43a10d88298c0ce8e3b887d276c883d8bfc0b212c62fb3368cd67cb47bf0c2889275684821ef62f701d82f13d8d02a3d883c58bbdfda7c9833d8b9ccda36962e33639b358b7e1be1e68aed8b2cc7636962c335a882d8aacc8e3695b7302880416d5cb8a0ed590334f9b726cc9a0a0e98ad26409b568a5c9da823629301a82f136dca9636d62472fd816e0ed604752b82450f3e0460f35ff321e9ff188fce6a88ec8e22bf623732a845188cc71a3108451882c1620ed61a7)) (q (ReplayFast.packedGroup 6 0x18e8f92150412f18d812e5445f2301489a208781756c3c5b216f98e5237d45629b91c1235c8de2358c09239cc062395aeb16b8a116b2c5b22845ab73088bde2cf83e9681da1e6339a2e16f8a1162eccb68a94deb6c38dea37d8e026da4deb6c28dea6c1513f6c28e126c1512b1a7a2bd449d1266b2863a6ad5127191862e6ba511b31a9fe542dcdce8f9507737381f677c4b8f212870a222838a0c2a35e8538b8e90c50271bc88a5401ca62815424305882413d7d65e2eda1cd1eadf2e1ea8af136dc7767e34a8f22b801e00f82ee7c88af9286c416865440f3639b090c6cbb22ed8ab50b9c31a10390da100831a0b9a18e44e440f4318a1a10390b60c082e60c688ae00788b600f838244e8a967d58c0236d8a8e2d789fe44a82f2447815e0b390760eb9a063d0892a83e4a1b0c684167fe440f0c682e68a391390b9dffa286831a1038106447912222b8c8a31b82e63688d8a7fd9129286d1260c69ffa43190b644881064478a1a8ff91290c6d13a00a80360c681fe588913d0c6d1260c6911a428913a7df98ba42d90c68ef90da0c083820f18f5e409900644f91227629d8e4478dba2895f7f06c81ba8ef90d962ed13a449a1ae436802a00d81fe1049f7e43190a2007803662e912186bc31a58091197fecc8a3248c9a31f8c6e41658bb06798b90c6d0c62fe83863a791263038c8a3248abe32688b231f8c6e416913e58890da86b912a2aca22a42da1ce2df8c020c69122444897e7fea06d88acab22fe83863a78c0e0b39fda3ce91e63baa15225f90a2448a20b105a18d86bc8ae77482e6556841642d82c24289fda3ce91e68545c6371e9c6216a9ba1211ca12211968186ac3fa0c4a1a9860d55a58595957b3dece0caa3a56ddc6a20805b1b6c99b766c661530e292595afc4025af5587284958688a58bb06e98b95b7ddfa7f64ad72948bf22ac88be2d896de404902e26a8eba2b55f7f3009f7d851cb762bc60a7556879a56542e72ff82e5148c5228df60478c7a421617cb62399985d2efcbca2ef8b59679cdee37e99e5214c852882603b21f8a11804c87636b5fdf0a081a57d9ccd63275f633599f311e7c0821e7846d7a5cca624b805d6d9c51a8da4d4f35396a126dcc0e25f8eea26d580f086980d612d84a3ae984d501c2ce0b2940532cd85a1329b851acc40230881de7f7a1c632c86f21ac8bce0e48b322d59b6631d8d1615d86ad1acc4020779fde87186f21a986b20e49e9526dd01226d5f4301d9f420bc5f5b0c09005622cb6a7d853fb2fc897e296a012059a0a640498890f5c30206d93fa0f55f272cb8ed17c6cc0287358bb05998b97c3ca8a8fd5f0b818a151771cbee7e749372d888be294890624d5d5f084a3450f3c38206d83cd622cec226d51d70e0908115ac68215a47bb0c287b91e8c7a2475433b7c983395cdc06a80e53fb52b95dd0f3c6ce05983cd4fdc88e4f153df70599c61969c594f4c3822d9a3494f3c3067c247bb1c2838a21387b94f1cbfa219a35d46ac4aa3798d1a3b74a1328493fd34ec3f20fb8b562f69eed2c4c3827f44b0b3328e6e31e8d39284ca122c2936a4f18c02762a18e8738d3e77191aa0468b1261153c74b48a122c293ee36b8d8a4f1a1960699f5a46a53c734f9dc66da4a13284924e10493fd284d4024ff8b0a28483327eb936a58884164f3a14646a92d24cc80d20e086de46a9eea293988a4fd81ba811a0c94f0c0d27f35033105a1ad284cb0a4da87d61f893fe28493c249393c65008e8e5889f86614a0ea4cc8bb236e93f640c91aa03486de06e8a662c6973540cc4167d99dd286393de4fea1824fb4a131f8924e4ff87e21f58b0a4da8a124f493c646a93f603486c662290324fe588b7749fee228811a34f9dc662253d34ff87d610593d277493c64fe93323999e124b44a134ff87d62c2936a2848416774a1964f493c64fe93de4cc82d21138b6603783027c653d3105a27a90e9f0e2209d5d284d3fe28491aa06f93d27b4940190ec4067c153d31f593c64f4884e500862a58882064cc888e66a889a67364371009f112c2c7de2c263432fba3412c2c7ee2c25d6b2fda0a53f2c70a3f24b0b0d092d25008bfa4ff9eea2939dd24f3924e0c183461f9962222684162198e4a4cc91aa8d7a1860e088924f4906e76793c27638f3a2c28dce479901e75a93f5853c38285364332c387b9860c2d2860642f2769c89273c07e27362db1a3a2d990ac42604b80963b95e672dd9f2d017c05e7996427020879211b408b3018089029c0a60d68109043c10e906c0220665f6b13f9f69356c2a635658eb90698f663a85a264164236a39aae1689a998c7e422171a31d908dae61649b35144c06e144641f9079a8e1709ad5907c59e1659a99905e416058816a4c3641b9069ae61679b35906c5ce1699ad5905d1fa05b9175904e41263a8582639641316b858a6a3640f1e88e71900c57e06960ff1e8a15181ce07216f85a66b360736b9858a6c25b5763b990616398e93c5cf123c5a072) (ReplayFast.packedGroup 6 0x12c04a8c9857e2ae852e8a097160188cc20a2813657880ea0bc97322b491fe1d884523dd90023be9e2e0178992247811a1d683320b6816666895650bcc78e7c54137012806a0bc40eb0a2804a14b80ea5c6895a8ce811903ac28a03a804a2aea2825c5a32610f8ac204d96fa184835e564822a47f8ad28f9435f01280660a2852e8ce99bd04dca4e8c9857e0128aba8a097160188cc25c187561148f764008f0e0a28bc62ea835e04d956627f83a6267916e29c88c104dcbc62ea806617f813627e819d0d7ca4e5c5857e2f18b362ea959228f852655985fe5c989fa26688c2247835d149c21e049a36d0a2c04a1498aba8a09716589843e8c9804a19295e25598212018857e0a3828a097971a1868612564899e7e081265cc81767769e2d192caba2b183668a445278af804903ac04a33180ea8af804a8c9843e186828a58940eb332973233197260128aba8a09716330806214ba32615f80ea256811a1d683665789a262b48f764008056232956626499a103accca5cc8cc65c98c720128aba8a0971614ba32615f843e03a95926dc861a1499626578836e697891e04640eb0128aba8a097163318cca5c9971a03a973214ba32615f821e55996260dba2ba04695e22479a5d03ad7325c9804a2ae91fe2b495e28d28ec65c1404b012a3465be404b03a971a0128e0e5ca404b03a971a0128e325c7404b54780ea5c6823a01284d68d98f763c08aba33f864a8a5843200696ae02680e6247892a23f9715192c0ea5c68e265c940eb547804a135a3663da8faa1aea32610f8d3634a971e6dd8cfe03a959208888c65ab8432192a29618648c78c9857e19086e103acd366dd891e03a8a2e2318aa96ddd51e1ae8d3634a971e247804a135a3663d98f7e8c2972934dd51e01284d68d98f763c086ba8c9843e8c7959234d9566186822e039809a5aba0ce7f74d3754784d6012a3663dd8f028c7959203a825a34da0aa7f74d378c9857e9044d2b8c9843e24ca37a18640eb547a36a03a971e2a6ce2e5be48c709a962503ad6fa8dfa32610f8baa2c8a39603a972a2318a9a34aa1e21844d2b01284d68d98f663df80ea5ca86465ab85063428f763c0a31e56480b210ca37e2af8ac604d804201d9b7657848c75be804a135a3663d98f7e19196ae34285063dd8f028c79592400a32610f8d36185861a231962503ac4d6012a3663dd8f028c795928df90028c9857e33f8a2e8ee96ae02680e603a821208b8332559a2ba5789b7634a835e904c9922769a765c54d2b2b08aba34a89465c5805e8f9ce6e5cc5b7701284d68d98f764009b7625197160179eae5cc5b77135804a8d98f763c0a31e6dd63bb14195118e5c91e8e55b775649b762798aa228b9fdd8e5d6fa2aea3965ca8cfe8ee834234d63bb5be9b773889725192e32615f9b76564970e19286e18e5c04a135a3663d98f7e8c2c6465ab85063428d3637d972534dccc634d4647191a3098dfcbaa2c88c298decaba247892e5c589d623c636b2ea8b222288c318d9e32615f9d521118cbe32a873a5cc9f165c7635f33fa295259ccce25949332ae89314f9cad226993e58d2caba2b1878a8ee63278c9a34722896257e0c78e7e05f172b08aba7c5633b0db96258c9d6fa8c9889a58963275c185aa28462972b08abe331a0d97f7ce0a5ca4d831848a1132dcd5e3764933247892e24c97168a59719231cabe2b1843202c813601080765788d0a7f7972632da1f26dd971636088c63328ad25cc631f02582220395fdf18389e67f762db1868a118b0c0768de62bf09c96250bcc2f25895b730198abe2b181366dc435f2a891e25c642f32ae8ac60d782f18aecaba2b1a2f55ffcb225ff62af161997d649d9268ab993e16899558abc5ce1699c59649d96671a859e72e591364485ae16f858a6ea591364499261609949644c58e16c99117e9c5ae16f9695795dde27959f2d7e0ccd67e95f573188c663755e9f2d89f810f3ca6e0f35deb3999319237d2ee237945650291c20f3933d737c02600b81f96c0cdd67b59e9d151cd52197a2c677a85456bfc4fa7d5595b6c09afe6c19a9263b899e2499a755bfd6fe6564e179048e15735e2ae7358e1273762af37b8dfa73460d30e5a0d1090c6da0905b7704d825a28b80b26dd55c701495c546cc65246c62a704da339297c9062975a770189a75038c04603849372f98935401cb6a4014adb2d98ad98a6c5ae8a660fb330a0f904bc58e04b6103179a101356c752356627b3579f3187cc25a87c5ebf0939ebd32ecb668c9405f32e805d88ec06e8d9622b390a3955d8c8b65d8557355c82e56d9c06e6d953db17ba2c135fc60a4f641570558d7d569d5a60b961af1a59e1631da2ad0adc2ae0ad4b173038b15297cb6229760d78359851853cc0688e57470e7974580fcbe680f57635d882e583ec06223248570e2a0e622388550f4c3820f460576469fe57fdda3a16598d57f9c6262845f7f17a81a569dccc269d841d7d5c0aa8b655131a8a2b93e4cd52)))) (q (q (q (ReplayFast.packedGroup 6 0x33f8cd2327417b57f8e1a58141735df95f242e95a904bd60626995f9038c5ae16d9675014e2361148cbe5fc400b014804e5754007001876e002405f32a8ca65a9400b001858a0578a1214d86ba1dc8611001c0061ce95ea002805e5d6906a5d7405f013858a04a812e3dd8f0e0179e5a05e81725678992084823608b976a54a8a2e2a8895a38b976d017c58a013812a04b8f763c38aba2cd8b2201780e25da823605d8992268977224088f200680728d78971038c05e162878605780e20728cda8a241cb14d86ba8b640e316285361ae815e275a2d9017c58a1e19672013873a5d98cc21148f663dd90023c0805e1e39779017c8aa58c804e2ae8ad278b816626791fe5da828e09a952a56784d690a82c6038400b0728786072800a001858a04a82f25dd95ea5d696ba017804e0e98f963e78eee3c386468db9e5a54a9632084959e028835d0bcc772072c00a001858a14d86ba057873a072876e36041cb162812a5dd96ba59c805e12f8e59002c1ca0028006162812a1ce804e0bc87721de876e5e696765e8805e32f958d109c7821df97a10bcc58a04a97765d6805e3e58f6e04bc73a1e1878e59c812e5de41cb001858a04a873a57a960e01787721de8f9657596123db81c904bccbe114400b00182f2342800a5838e0257f400b1ce906a04b87f6002412f0e9804e210858a04a85361ce8bce2f2886e04b907a3f98fe23fb883a1c7862a18e86363db8f8e3c395c2152a36e56b8c3e08b845255484ee5a742f32f3884200185361ce8bca0bc84261fd883a1c7907a18a863a18d84b602c95c1109c73a41a800b002975d0bcc8420bc85362f38bca20d42f300195ea002cac22b187c21cd400700288022f3815e2108bca14d870620e812e16286ba2b08abe2ae8006576843257382f234587ea7eb8612119a0da18742f300288022f388422f285361c1883a04b81af382960d056c6a2117412f210858a04a85361ae815e1ce83a64b1861211592b241e86c68db8093193886d001c00a200873a18b907a1ce858a002880204a862e14f8f963ef8eee00187b657c40071c387120018c4e123400b002880657c815a014858a04a84261ce82a604b805e3e58f9e3db8fbe111845212e84da12f8c423118cbe1c58ef61ec80920bc878e06b42f35b0959a5e241af5fc83765bc412f056800a20186325ee880604b81ae014858a04a873a8ad8f663e382a610996ca35396a23158ee602695aa59197b254e836e38b97aa14ba35e00682d906bc4be5b2412f014858a1ce81ae12e84da12f96da5b082f25bc8cbe1148f663e3812e59e96e106bc636162873a06ba2b518cc2a605680520028806162873a10c97ba5df878e5f08cbe1148f663e38f368eb87b218c812e5eca35e38b97a91d0cac22afa0dd1c6c4ee8bc463356a83be5ee45232f2a109056c00a201815a59f428b133968d056c00a2018159075c466284400b162812a00281d60a287861e595ee5b097a218b8d5a789853d0a2d65a59d95d618b878e14f96a63e58fbe35641d7162812a1ce843e014828a0a981d5002c00a162812a1ce81d601382a60a2852259d8f961e38fbe35696a5148c53e849862a560845e017969d117cd168c39e150a2d27a6f48549075c58a04a873a57b95d61e380525848cbe1148f663e3828a017960d002c00a1e195ed002c58a04a800a3bc8f9a14f8632056c7865df400b0a9804e1c1858a04a8536109815e1ce871a3f08c5a314854a3e5800a024815a13a815e14d87b2024845e10c858a2f38bca2af8ac62ce959a1298ed220f8522075a07e1d0875a181474308b8742465475b1fa99bd1d0c22e138918647397a9181c78654c452311893d5056c4322f38bc62af8ac605680421188a11117c4322f38bc62af8ac634583be12c815a117428b3e38f36152853e8498c5218b87121c687b20a9957e0ef95d9083c15e2ea88ba2f18a0a2ae954a4f99501017c63a8b5404b01296620a2820e0178786148435f01b851a89d420f0a2a3465be804a598820e01296620a28786547a3465be8bc62ae8baa33482f2147835e5cc86027d79e06798800e55986065c58a0a57897262698ad24e6945213287525ab97021f08375083d71e08386061d0420f5c7875a01296620a287865478b362c89e8e5c5896e24b820e7e09dc25cc88c6578420f5c595668d196fa2f18baa5c98a0a16f820d231d51e01296620a287867a3971624ba3465be84e22ae8ad20d0938d1d6e3465be804a598828a1e1908a1d0ce1a5c9464b21a8a11149d87a3f0428b0a2970601296621e58ebe5cc447b2ae83410b6c25e66f428b2f28bce20d97062b08ac61cc97025c387fa11e828a547804a598807a8d196fa2ae835e5c782da13889320d0938511ecac601296622aea31a55997062b08ac61cc97025c387fa57883a61d092e50d7c51e11e42db2ae8b362c8896e25c89da7a2428b012966242297265c1804a5989b663b1973104dcaba2b1a31903accf6027404b012805f5c796262288a99) (ReplayFast.packedGroup 6 0x27919a342805e7e9817a13581ca142a2821ec81d64118df63dd95c25f58f0e049821a2698175075c73a5f3876e1e38cc25dc94fe60041cb552878e3ae955505ecd0a01780e35a78df65a5405f10d8ac22af805d027c09601c809e136889a592409f226961901cc0960248052001804a1ce80e20278c6234281d60e9817a0138bca2ce81ca3b480725a78e025a3407312ea3e28ba8ac22b184da56c9e5a4b58f065418f6e01c845233097c9075d6761369789072c7b207587c259c81ca59f41d71ec84da1f0976e5ea81cb1fe852505ec17a13684d6550417b54384e25a3409f12e95be02580e2057809212e8052001804a1ae8bca2ce8ed21f584b202a809e4b583a605e9675027cac22b1854e027986905ec4d654c409f10d8ac22af85567d98625025c09212e800601284360578bc62ae8baa027815a05e80961c681ca154a3aa7758ce628287865e497a25e185be4f9409705e8006012809e05684ba1e5809654c954a55585de16f9dd6083953d025c17a1e58006012809e056809212e84e21e1804e05797925e8978a1dc919a05c975a568978610a82a6049809622a8ad23b98ffa015417b001804a027809212e817a1e585b60568436075a3aa072954a3b19555072cabe2b1806e8b4417b05684ba13887960e985b6013815e3af97f21dc919a05c977a57297da10a82a6049809679688aa77941732f18aba2ea9e8a3c98946281415b10d8ac22af8d6a3378c9d027c09212e80060128aba342809e13887961e197f25e285b60e9815a1799dd64b38ad25f2415b5e281725fc409f02484ba001804a027860616d83a61e5955605685e63b19549056caba77592ce2b4953d027c4ba001804a318806e11d8abe2b1843602a804215685521f5905d024c4ba001804a1ce80920278c6234295fe13895021e5878601b961257b84761798159027c73a001804a024805212e84362b08abe027950213895fe1e58786334961257b8c9e35a815b3b19605027c4360578bca2f18abe2b18b3a2ea806e1c680aa01085528ea8ed27758cde581812e28285be4fc409312e84362b08abe2ae800a57585ae13684d657f95024668d0a8a0957e57e81260868cc21148f763c3817604b805f35a9fa9014c006012809201495d601784ba12f84d65769502345869a8bc405f001804a024800a01495d616b805e55f815e1ce8bca2ce84463da8faa09a95da345869a02781ca21e9eee6c0405f0248052001804a10d86ba057952e44a887a189a35e38b95fd014c092001804a014805e10d86ba54b815e44a887a189a35e38b9789017c0060128436024805254b912a21e86ba0578626056a35e1fd857e1a7800a2ae83a601780ea05e863e0d092ad05ec092001804a10d86ba54b815e44a887a189a35e002857e1fd815a01780ea1ce886e3f98f6e8ad967d03ac4be0a2405f1ce805e596844655e8f71017c4ba54482c5014c092001804a017884216d83a603a817a12e8052560958a1358d161a6a2f253e4053024800a001804a1ae815e1ce81260869e5a3c18f6e0148626027965a57196e1014c4ba10da35e014874234582c759684da5b640531ce87ae014965a1f0966d05ec0ea16d80920028006012873a05e9e5a3c18f0a3db8fea8ad965a07287f621b417b1ce958256284460728f721fd957903ac0920028006012843603a84be2ae83424af40eb16d86ba05795827968f063bb817a5a384ce03a417b210a35e7f9405f024800a001804a017817a0b1967617b8e225a542c715f873a12f84463da8faa09a95a217b878e56e8eba572426b1909e3d05ec05e15f8092002800601286ba057817a17b887a35d878e072965a5bc958a5b881260869a263dd8f6a3c38f023ea81767c8899226996d65b4826a004807215e951618a84d678f426b2ae9c8a23d96da247894a136a31e54541cb345869a37880228b384ad05ec57e35d84361ce8ac22af96765b08626345869a8d78c9e1d0978a0148cda1eb97a23dd97861f090027a584aa1409531017c092001804a017809e6ba9659027cd161a6a1062838022869405f024800a001804a10d815e2f18aba2ea805e12f84ca13396765a3950e1e3a35e8a096a67e9809e5a5405f35d8436017817a6ba967505ec15e2f18ac22af8aba2ea878e6ba96a65a38cfe8d78c9e7e99696333809f28293e65a1405f1ce8aba33d817a1db878e01795820d08ba5017c05e33d809e3e08f6a8a696725a982a609a967d05ed67656885ae1119e7a02741733b197e5024c7861e58772001804a10d8d76072873a2f38bca2ce8b3e20c912a0bc87d20b185b605c96ca57696ba562804e0e987fa0249e5905cc5b62f28bce20c8172117817a57a85e61fe87b64f2417356a97aa05c84ce85580e9117c3a6117959e1fe87b64bc445f18f83a601385b67968f0a3c38fea3ec886e78f87fa133976d0b1d75a5e895ee5e2977e56882c65b042f335d84362b08abe345869a327846688342c70a9826b1ed84ce03a8fba8eb41cb2b08abe)) (q (ReplayFast.packedGroup 6 0x1558ea63aa898a17d812605c885a3a88eaa00f863239782fe049817221683862fe8ea22ec87f239d8e727a88cca2dc811a1549d821f09cde58e963e6b59a9a60f9b326ae99a635584de33d905500fc2fe04981722168bb2193812605c885a3a88eaa18c82fe1fc812605c885a2ec99fe1cfa0020b29d8200b801600f819e1218afe2bb88e2276a0d64529b2d121c486487464f8129dd204682f68009152191d8a63ae989d18fc8a23aa8ea615b85ee15582fe04981722168a1218f864648692164848d8e14e8442720a1fe6e746473aa8ea615b885a191925248a8d8e110864e5c49bee760801611b464f87f9a99191c53a2239c7518fceaa3a9856e04981722168ea22ec863e6c985523639b362239d7236999fe5fa940518fc12605c8ea23aa933e0b2885a67f863375c8551181ddd239d45ef22887de3aa8ea61bd856e04981722168ea21ca8551177c96634f45572f6889615588a27c445572288eaa3a8872a04981722168ea62f683ee8e185536f79b15048d43a6f6948a2218121152dfda3ce901e4798b8e0c09482472a07a51c45374899f0249a4527399908113bca1e832448f43f873e87890d6121c446114447b69c9a422019a65117c00e80d44534a4a17e223925d111c3025ac94e910ac2ca4f044270e19ee283942ff05c82fe2eca1ce2f6965e1f884234d89f02522438b3849bda73b42ff2eca1ce518404f013986d0bcc01280841733aa944a0498eaa2ec817287394a105cceaa2f4927252882ca588934a0e0830241b8f3a3d091e67d490360f1844e06c949e8ff91da06e988a5269d9252441273aa81724c0812605c92e9049c2f27c092f61f881250bccbda049965e05c92a5049c12648281730498bb2873920d049d2ee04996224c741274c78eaa05c81264bfa1664a84127213817239d83320bd8eaa3a6931a77a92aa2fa82d2113812640b903e40d88824798efe4218eca0bc91761be8e2269642f30c0a1525eb988a4c492de4c282c7373a09905ccea23aa8bb28ff80e27ba82c229393064aa91767c0838a4bd8e8e6148dba0b193122a0a0ea4c281724b742c70c08a22401897e4c29d8a4c3420f3a3820e61442a73a38bda90d832a08383f68e49d810a2cbda2ec83ea0c78b32021426b3338cca7cb420f0ca87d20fd87de54441d72db8bd22f28bb27628a0a86c82ee00982ae82f41cb0c0838681a8a223ce8b8a7e641af3188bca2ec80867cb80260ab88da82f417b2eca0062a38ece3a88e727d1808634482ae2ef4177005811105cc88e0f5415b22383cd04bd31e0b29295049caca0bd9a6e0b59a79048dfda0bf8809013c04e70d40eb03d837d038cb6e7a8409f2ec8c31024c6128568a1101cccde867405f185968228440578b98dad014d8821349cb5013c4de6e1400b36292c9001c05601c86ba057809e7f9809e01481ae1ce804e015800a01c80921118f723fa805200187f678c80e9001c73a001804a014804e01c805600280921118f663df8f723fa8f6a3ea805e35a8f763c39dbe15e8122038821a8db80eb3829799038c05238295c1017ca122b08ac618a854e78f8e2e38295c25fb979a1a5805e0e996ea5ee8cf221b84861fe87b21cd9775027c07280e4097252a00d024c6ba0158072024a03a0579fe5024c05601495d601c804e001804a03896760e9847a2f28b3a3b492c101cc056001804a15f9fa6025800601280567e9805216b95d615f804e11e80725a18d6a10d8bca2b08abe2ae8b3a3b480923278cd65a98ad24ec409335a8c62369407335a969e10d8bca2f18ac22af8b362ce8cda3278d2286b8a4a5608ed24e98a165a289d636c40571e1805601380060128bce2f28aba2c88072027857e16d809277595ee5e28cde056978611d801201b9cf254ca39e24b88324e38ad2109409f01c80560138052001804a1ae936a1799722015805290140731e1845601c8a12024c5b616f979101cc05601480060128b362ce815a13a8d21015c786057805605c804e0148072024812e0e9809e5f38aba14792ba2b48796600409f2698df65f54093014804e015807216d815e2ea8bc605c8a0a02483a65838df658140934ad84564b240735e48df65e64057001a102012404f001804a01c8056024805601c804e12f8006012809e59d80e317b8a11027c05601380ea12f8cc62b08aba39b8ebe5a9405701384be01480e201580521e5809e3af9801027cec637d9809015c04e1338422014815e1e195ee5e4979a5e287721e58d4a33e81725d697a25e18e3e32b8ad222a8c5e400805501cc5b616f80727e987865e4407316d857e01384ca12e8006012807203a80973319e0101ce242181404f01c804e02585b61e196c1025c07202596e20148df65ba4097013800601280931798a11013c07201496ea12e80060128aba59685ae13684d65b695168a096d237d96e235a804e2649e7d013c73a59695da0138cc21148f764008aba2309e2e2478b0a5bc407312e8052001804a1ce8aba024804e0258072) (ReplayFast.packedGroup 6 0x3a88bb27c781ea0a2a1e607597ea800834247f929210a93a9075cea20a2a1e600f81d61a486a204282e67c78ece2f6a1c60bf8eaa3079d720bd81ae0838b721fc973601c428b00f81d61a481ea0498172216828a38d8e1e72e428b049817221682fe0728bda00fa1c63a8810a0b99f1e075869207a88a60f7828a3aa912a0488bd22ec832a2a988d2282815e6088f423f1a1c601782e610f8ce601ea3de82082f60afa0021c192920b287650cacea20ca428b3aa912a3b38ea22aa9dfe2ef8b860a291e20cadd1a72c9c7a1638eba2849d225d486150a2cbd22eca28507aceaa075912a00f869207a8ea204282e67c788820ca889a04282fe3a88bda2ec83ea0a29f4a24897523359ea201d86190cac2fe2f6889a7c4a221075c03e2f6a1c60fb9d6e0fd832a2268b323aa8ea21cc810a00f82e67c781ca04882fe049817221683862fe8bd23a68bb28889ea209aa2fa02182c20bb8e5e2ba83b201a80763d3a122282908e2aa91e23b29cea1c2a169072d622048803e0bf812605c885a0e18bfa2ec81ca40c8dce83a9df2614a09a06c81d60b083b23ce8f424799f5214d9ef60f1918a622934d075cea22ec80e211441cb048810a00f82fe049817221683862fe8ea23aa8e9a2ec8c1e0b983d631881ca0b09d720bda3fe7748b6e7ba826a8be83b23d08f4e3f1908e0a98e5e5d48aea3b28426783847a2a881d6121ce8e49a442704981722168e9a2fe81ca0b083860bf82f677483b23d3908e00f810a0b983d68ff9eea0a98e5e3b28aea3a897523d08fc62ec8b6e8be826a3aa9d720489e0e109847b762a16a3a3985212687de5a6a1221f488a2878869a1858845109c17204881262fe81ca0b0885a0e182fe0bd83b23d08fc600f810a0b983d68ff9eea0a98e5e7838aea2ec8b6e8be8c625888eaa3078aa20758e8e15293410a9d59649d88da2a841cb1099622048810a00f82fe049817221683862fe8ea23aa8bb203884523b78dba072a3ce4a494da0b283b23ce901e8f091fe1058d4286394ba82194cd072cbb20388e7621692920b29a6e07286e622041cb36e9a5a4a482a668494da1058e3607291fd109c12200f82fe049817221683862b2845283a8425114ce8e888442739996222ec8ede36e842630c8b5e7f444271058fce4208f3a4a2915a8f09225056c2ce4f041230bf926204981720bf812205682ce51743d73a88ea605edf1e850415b4989462588945e4cf8b668bb412300f817204981222168bfa3a88eaa2ec946258880e28ff933e0b091c24249fda8878f3a51091e63a3a15283a9459048c2fe498410b3a88ea631c8c8244082fe8c8810a8888ea22ec80e244c410b10b843a3a88bb23a3a3122cc9ea239d873e878913100fc2fe04981723a88bda2ec803e10e842e8c8810a3a3a3120838b327a88e76123410b0bf803e8c8812605c885a04290e243c888643e90aa3a88bb258890ce8d080e243d410b0bf803e8c8843631c843a04981723a8810a2b28e660b58e7a11e410b2168bfa04290ae42c96227c090a5042c43a0b2810a048910644296228ff90d21099099048c70a2219a61042c2ca43990ea2e39622432403f0bf81220bd810a05c812600f8bfa05693c62239f9a3d090361139435056ce76114403f0bf81220bd810a00f81262f6815a05e83d6488928e90d8e660b5915639d9a590f5d622489417b05682fe04882f6042803e0498ea20b2817a58898528f28e7669682a73888e2e4369a8669f8cc654d417b049810a0488172216838614994e9056c2fe888812304882a605682fe489415b0a982fe0f592960bf812605c8ea23a98bb28ff8b6e038985205e8c6237696664a1925e05691590f5c2a604282fe04981727c0885a2fe8ea22ec9256499a3fe45084260b080e10a9cbd2049817204282a60f5812221683862fe93628ff918a10a87de4c943d70b283862fe93c60c0888e7e68f3a3d091e67d4943a0f1a3fe06c91ba6228f6276494210a9c12204281720498bfa3a69f9a3ce8fd20a982ca2e39d7622193350a9d3424fd940d048c10a04981723aa96220f582a60b281210a9d6222fe8bda3a3a4360ca98520fd82a67e681b228c8f463c6920253095de50e43d758882fe4a5410b0429622518410b04982fe0f5926200f817221683863a98eaa3a6940a4cf888e5eb8f563f5880e121810a6be8e36388862e18d9b426d29abe83399a9121c416518410b2239afa0429b4d0f5c03e12182fe04981720e185560f59409155c2fe1069afa1559409121c48605c43d74cf91c249888de0f59d8a51345571b391c1042c63a1949ada8e199a900fc89615585ee18f86fa00f85fa17685fe22882fe04981722168ea23aa9b266a685526b598f61ca9d821f0985200980167379aba59e810a66986566cc983e1318216464403f15588a200f812605c885a6c984874cf888e502403f228863e0498172216803e121857b6cd8eba6ce44870bf8ea23a98eaa5d4862215e904e0bc9f4d00fc8a218f86fa15f85ee))) (q (q (ReplayFast.packedGroup 5 0x21d85da0fd9b25073c7025948a860738d3e2a2829212793b5154c5d284087026d290723ae8ce66d4454b12f84ce6a79b4614dccd234c452737285173a28ee1127dac613184d260c449b7c99cf9081c0a208182020e4965e896448f3779f563d2447b77482f9114cc7a79043ef20a906220d43c76c69bde15487fe6b441cb1089dd20fb83c61b986f6114a22207293bd114c7e23d793264df88924db44478749f8e3ac872e7558a820098016044a091109ded21fc41cb0729f85108c6f64ed43f73b09b490fbc8966c983c61bd937a21992bd0f7cf224dc43c71b986f61f587ea4db923e4df93be4ed9dd258893ae4c988924f492bd0eec73a1fa8346046438b30189850cac2ce3cc9f6d0c8c98240342bf3aa883d0abd9126f29c6a1659965055c572055856e0e78bdd099e0726d5420f6a29a9e1ed9a9507ac56e5d18571075c14e0fd41af1a780a228b826605cc14a080412f3078c1a3774127095a179048ccd21458d31042c2e6376a176374406b39a9f3900fc03e01a90760bf81ca373812204981724a5812e4d88b8e614948901ac1ca048817207584222ec8ea20bf81ca1f7806a04281d604881264a5817b8689361042cb5e7a894ea2d9929501ac2fe0bd82c2075812605c806a2d78b720839fd901ac2fe0bd8eaa3a89d723a382e6042803e3a98bb230781ea06b97523aa8172049885a0bf803e0728ea275c82f22ec82f63a9810a0b98e8e07a826a0af8c1e06b8ce239782c205e83862fe8e9a01a82ae05783ba3d38ede423869a3b2805e2268e2244f42af05e82ae76c98510abceaa1868882561406b21682f20af82e61f4832201a807684882ad0afc6e622588a235e85510abcbd22ec8a0a0bc90520ab888235ea27d0abca9e15f862622682a2478995a3889b6107ac2f63278e7212780860ab87d105ec2e6042803e3a88ea607a81790a2c0860bd41eb3a8a1e63a381d60bf812605c885a0e18bfa30787de07a82c20bd81ae2d78b720ec820f07282fe049817221683862fe8f427d493b64a59fce037833e4d341eb36181ca04882fe04981722168bfa3a68bb25fa81ea3d3908e3b28e668f384464a441eb04882fe05c812621683863f3906e4a441d700f8bda0758ede2d583ea04981720bf81ca871810a0b983d62268ede3aa8ea2614872a2cb885a0e18bfa3a68bb28889ea28be826a0b083b23d3908e07aa3de397838a3b241eb2168dfd075cbda00fa1c60b981ca048810a0bf812605c885a0e18bfa) (ReplayFast.packedGroup 4 0x6d49e5e1d3a15e6c9448b1079b3e3338d2e369848914fc3f612e9a9e0959afa14987f66b685820008f668479b3e38b9b46333855234b848b6d2894e62e9841000c62a3df8f8e14fa356150800266a8c4a354848a6d386a26af45536a782566be9ada16083f612e87f61548dae36989f22758dc263e9b426d382363e445533aa88762ad86120e7807e27c819d0fdda9e0959afa149862a3aa87f60fd9ada16080626d184da32a936a21d8ab61849b26185a1d215485568479e5e1129b3e6d4873a27c99f9155cf663e385423518e3236889e66d045534da8cda3358d9e6cf9b527539a0247a8ad24eb40631608d3e34c9eba333891e3289b4a6cf904a0188f963db8ffe5a488c2610899a7869b410fdc2566be852615385660fd9b467ae9aca6d243f75918eaa30784da2e9936a63e85aa16c9b266d29f7e20b9e71095c6ee073e03276381ce1b98dc21a1868e2849ada6af8d8e6d28dae406a27a6a79b4616584c663e93b627d9ca1073e0323a28b4e7b49d8e3aa9fc60739ada0fd8a121c08d8e6d28d5e32d82564069a9d095c5921659b2663ea01227982562748a3d0fdded23aa88766c9882a20d8ebe0e69e866d441cf80c8b4e7639abe35d8eb215481ce)) (q (ReplayFast.packedGroup 3 0x6af84320169b4634f8d327ae95b62478cd23338cca6d29a9e0fd9b3e6d485b201884d66979ada6109a02158850a25780aa03e82b6010405b12e85260959afa1529abe138984202a9ed212c40030959afa0008e2e6d140030169b3e0959afa14987f61079ada0008f668479a9e334851e34c405b0959afa149862a1fd844a3338d3234b894e25198426d0823a1b88fae3e98f6e0009ada1538566016851e6a7444b0959afa18a87f66d1841e6b680023e986e20848e0238c8e1a14f9b4e6d09b4a33a89d68a2441f1538a11016c41e6cf848a6d18caa1129d521ce805a6808f86) (ReplayFast.packedGroup 2 0x6b685821648061000da9e3639b4a000952663e85ae17080636be88966c9405b1f98475000c05a00080623639b49018c05a000857e0959afa36b80626a7a1026b685861629b2663e887242240635918eaa30785aa16085ae6c99ada63e881a79c405b0959afa149862a3aa87f612e854a))))) (q (ReplayFast.packedGroup 1 0x145406321d88a61bd81cd000ca123639b4a000a1020008d8e6d2857e6b6806263e859e6c9a0327638872886406335f87e642240036a78002) (ReplayFast.packedGroup 0 0x63318a01d000c06200040fb34c9e1e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,34274623550),(1,14524141822477),(2,14041887299612),(15,66975412),(18,55399466),(19,2143214871364120891942),(20,2143215221273492738599),(21,4277660736071227532),(22,15692379277956),(23,8316454741559356),(24,64343764),(26,8072368540183188),(28,8354456611933320),(33,4403268670215762066),(34,16796194523781),(35,15146926024837),(36,12942928595084),(37,14596634151561),(39,33747742880),(41,11565176787588),(45,4439367835568381575),(56,8530109511592084),(58,523173590245163783388996234),(60,7472923698868871),(61,3500503712831706249),(62,17554799163048),(65,30251779729),(66,8425176216738978),(67,3608941878620525188),(70,13766483845257),(71,2994939625224729),(72,31333114533),(73,7260167389125254),(75,62766766),(77,28367211157),(80,8811378329066123),(81,6133165420781190),(83,2310156276534588028047),(84,2310120247737564354731),(85,2310066204542032763051),(86,850083565147668361745),(92,7259960828305030),(93,7048439057683078),(94,7892168850291225),(95,58550957),(97,3699789372880132742),(105,27425579149),(107,16452051345033),(114,23801970728),(116,6836922257056388),(117,1182800013585709071676566),(118,14321487258247),(122,2356182993667414907051),(129,7259960425651849),(130,31333126341),(131,6274247718628900),(144,9575652813709838),(153,8315629299898413),(154,16042431721685),(162,4403268665779235474),(169,4403585948047482000),(170,14534585141962771),(171,4257602202084890669),(174,64317079),(175,17548612031642),(177,17553719923375),(182,5922058785329796),(185,105667),(188,24199113355),(189,28501422229),(191,34291411097),(198,29711228589),(199,42024595),(200,8318657934755985),(202,1533935066317859857),(205,37587527688),(206,10033596720490504),(207,19253272785428),(208,108713),(209,86580),(210,16309915047562),(213,8670639495398041),(215,11360360534662),(221,31320526470),(226,8318176627595403),(234,19524392069132),(235,9998206727893516),(238,26891067529),(239,32125832847),(241,12943197028411),(242,19662106279450),(243,2713463574772241),(244,9998689913027089),(245,8989294123900578),(247,4582072756907572776),(249,11016496292491),(250,21516596374),(251,3393298928511825042),(252,21516594318),(259,16241460797485),(264,30111259176),(265,17548612554904),(266,849632958894326690321),(273,10778994181239633437192319343614423826772624),(275,45656336921),(276,34155126446),(279,24199113351),(283,12392635386500),(284,15692245061797),(285,15691170269828),(286,7928874739770500),(287,15692245060228),(289,17556658220056),(291,2347050116869593862830),(294,1206513591393204647317671),(295,4185192351471260199),(296,16317842282664),(297,12530342776454),(298,15829952975015),(299,15828877659782),(300,15829951401606),(301,15829952974470),(315,1089945952003782355985),(324,15691842407049),(328,66968787),(329,34286171823),(333,31333109925),(337,2001149307240846345),(346,12805624387215),(347,16105367754923),(348,16103756617354),(349,16105367230090),(350,16799277072444),(375,4205426945293897864),(380,15691170269833),(384,13012184418957),(385,32942418080),(401,8601229854799880),(402,45120029),(414,7659993914521965582),(428,6415604758167185),(442,4258025584266135697),(457,12806297577106),(458,16655125670067),(459,16654588274322),(461,16655125669522),(463,8597929985124405),(465,3392910798193971749),(471,32005791904),(487,13011110677141),(488,16861684125861),(490,7755433906367141),(494,2201912642604132895),(495,4155541796699674),(497,7588219999861902358),(522,25282045098),(532,5119330199421596689),(533,4060769173009),(565,15422877698693),(569,14872049166469),(570,4132521344844763269),(572,16315023724741),(574,2106899606564699736713),(578,15489718126728),(580,7085755747341444),(581,16383072345223),(582,15833181032070),(589,4088545417140809),(592,4439755275993698454),(602,15970888681608),(605,6836922257054852),(611,1130697148568806995342474),(619,4602480243282624154),(620,11688643994617868),(621,577126495305366597022732),(623,12942929381004),(626,4511953607518947994),(627,2309849960702234670221),(634,15693453019797),(640,16245767637132),(643,16448427742887),(644,88108),(646,59085457),(649,11759150042456590),(650,32945580204),(654,8390194910039181),(655,14321487285390),(656,17551303466641),(657,16383207115918),(658,16383071587470),(663,5851778945556),(669,31998188233),(675,14872046561432),(685,17205013863066),(693,1534008740051973663),(694,11969020128410137),(695,11970670340647444),(699,32805067465),(700,15147331848340),(701,16796599294612),(702,16796599290004),(703,16797136160916),(708,6058736369181),(709,3811454284453059009050),(710,7448935515048132113),(711,7516303143849202714),(721,31317904009),(722,1533409364335669777),(739,1064788298824954388),(740,5118802502559740948),(741,16454885153966),(744,7786519121491432474),(778,30256771280),(779,15491466895520),(780,30256771232),(781,30256767136),(782,30255718560),(812,1736990112672209195556),(813,16455824940206),(814,23380213643801),(832,8213862748890262),(846,34267545230),(847,61182120),(857,8354875116201114),(862,17273598334602),(863,31853726349),(870,2236333553466789681826),(874,8354803970560677),(875,62232748),(877,15212286405269),(887,34154060974),(888,16448965138058),(889,16448428265639),(890,16386971754656),(901,6204153852401709),(910,16036111405223),(913,33752991924),(914,7931145443436184),(915,74784054865502219011070316880934038),(917,17548478867635),(925,64334004),(927,16383207119558),(932,4169151857939541654),(933,2347050046295766572186),(939,8847113526539938),(940,16454879108267),(948,34291182830),(949,34274623647),(950,66974958),(951,66972910),(954,7444245549811274778),(960,207625),(965,1289945344837040302727692),(966,217873),(967,221969),(969,28506688165),(975,213789),(979,221981),(980,147229),(983,59063961),(984,14179574227471),(990,22343102517285),(993,32935078037),(1000,8600133716494996),(1005,25411275405),(1009,215861),(1010,577218187818277337841174),(1012,211771),(1013,213819),(1015,3176173414194881038),(1020,8987851014893218),(1021,215881),(1025,2784586084132881),(1026,13766481484425),(1029,217933),(1033,25278890129),(1036,30256766609),(1037,215893),(1040,7444104811786046486),(1044,8174891275718697),(1046,8530729333014690),(1047,6556823552086183),(1049,31319215759),(1051,19523452548121),(1058,31856872077),(1069,17556538482335),(1071,4204719950711295108),(1079,27431622765),(1094,63820456),(1097,8385585190298159),(1098,32126883471),(1107,17281526635188),(1114,7190413071374861),(1130,17547939893415),(1132,3717098084220822031),(1135,4582917180491848719),(1141,4087236379032089),(1143,4295778346932706445),(1145,211743),(1146,8601302889474189),(1149,7049264362448905),(1166,6132957785691273),(1169,4295601049061874729),(1174,10068163423646225),(1181,16798347274957),(1214,3068228997557279244),(1226,8318859921670189),(1230,15691170269837),(1248,16034767653517),(1262,523249332865300922278940713),(1267,9857678891561489),(1268,5849485163033),(1270,31859234459),(1271,1737170469836129591343),(1278,5439181568529),(1284,31870767271),(1286,7859057904404525),(1291,14593540811322),(1292,7858231926919209),(1297,7894105345779741),(1312,7260786947824671),(1323,147217),(1341,5922471102452356),(1346,12185801661065),(1348,32122162831),(1350,15829951401609),(1352,15832234676391),(1353,31855302285),(1355,32123213455),(1361,12389946041479),(1363,4131889198145559180),(1366,30254925972),(1368,3212344186721561108),(1370,2960001043836194324),(1372,34150385297),(1373,7332188635869841),(1377,8316454204688524),(1381,32808217284),(1382,16036109831814),(1385,31734471363),(1387,12530342776463),(1389,61179560),(1401,1016519721563463126084),(1405,16448426692230),(1408,49102489),(1410,59091609),(1413,32928516757),(1416,66962079),(1427,12393307523721),(1428,16447756654218),(1431,41759897),(1433,30255718093),(1435,16448427479207),(1438,32140284584),(1440,4258024827678390317),(1446,5922058382938758),(1450,9997661133616145),(1453,23376050819604),(1455,24607800977),(1457,17556665624210),(1459,30241013390),(1463,2994729975557140),(1465,13696690890888),(1467,2254040225876890908720),(1469,12252776573075),(1471,2254039801739206746124),(1474,4403828865614538797),(1476,8316455009966139),(1483,2180108711771348426797),(1488,5660817893910927901),(1490,4295322396969738382),(1491,4294054382359633578),(1492,32946874533),(1493,7048441742037636),(1496,14319869312144),(1504,66958011),(1507,2143865151686605611144),(1513,16035036089990),(1517,4295672793815668390),(1519,16860475116164),(1521,1182384348190868744244356),(1524,16310720350852),(1527,16311526185131),(1528,63822540),(1530,16317309627028),(1533,4023837646518253609),(1534,2355930438593145549965),(1535,17209454072986),(1537,31863169677),(1539,2887238926039522824),(1544,38133316108),(1554,16799269720072),(1556,66968759),(1559,2995696216324634),(1561,146193),(1564,4259572931713063465),(1570,9856644067895313),(1579,62246572),(1594,8316453933619245),(1600,302570942955811345881567898141),(1604,8315216172442157),(1606,8316454739974189),(1609,4258024827672092717),(1647,5921439236297348),(1657,16248972303886),(1662,32945576116),(1665,2179892397837290326036),(1672,4155541796699677),(1682,64345780),(1683,8527493062551195),(1693,2678969353654309),(1704,4402420664750877220),(1709,8811238461095578),(1713,4185192351471292457),(1727,32124522121),(1731,5781250957926957),(1753,64309897),(1755,31863166629),(1756,14521590422153),(1762,62246604),(1763,31870785736),(1766,4257672983957496877),(1772,31869474987),(1782,15418175088691),(1792,16310719302276),(1800,9575653082669580),(1811,8809037422996115),(1813,14592727389828),(1816,1921854294739407362602),(1817,4185967233640484909),(1820,32528492181),(1832,17553723324064),(1845,16386971754544),(1852,16311525660298),(1853,8596278272615957),(1854,4006810749039628455),(1859,1921998830070982023740),(1873,16799558127732),(1874,2199835731973388825),(1877,16654588274325),(1878,19661164658202),(1879,2180396800715292686865),(1880,25140739734),(1881,32944525492),(1882,2784864855931409),(1883,41756302),(1886,147225),(1887,1626381703966952278029),(1889,21246529566),(1890,59087561),(1891,66968763),(1892,15489718391438),(1893,27836912270),(1894,30253355662),(1895,3100011436192793),(1896,174877),(1897,532949359869978338324987537),(1898,213845),(1899,8425243860378778),(1900,32132126375),(1901,12186336434820),(1902,16797540657860),(1903,16311526184591),(1904,16310720350869),(1905,9998210889430041),(1906,14592726067728),(1907,27295045803),(1908,59091616),(1909,26486067365),(1911,23801450149),(1912,27432946341),(1915,16860746438821),(1916,34288017038),(1917,4277449768890374298),(1918,19596466991638),(1921,26488164517),(1922,32928518309),(1923,10844765995952660),(1924,7982875949593),(1925,15828877659791),(1926,31327604873),(1927,32139233448),(1928,16455287541928),(1930,8847524773337740),(1933,31871031461),(1934,17205151229075),(1937,30255718605),(1938,6838640511356036),(1939,32140282028),(1940,26757124263),(1941,2033040466503014632085),(1944,30645766805),(1945,16797136160921),(1946,760548303969697350079247901),(1947,12389946041485),(1948,4511953607518925965),(1949,32677140652),(1951,31871062732),(1952,16104159270543),(1953,32931145362),(1954,28507736741),(1955,26488166565),(1956,32808217236),(1958,31863169707),(1959,11970670339856969),(1960,8529765377337492),(1961,31870771879),(1962,31858448013),(1963,32944540840),(1964,32945591468),(1965,31871060013),(1966,31870799016),(1967,11978432912009),(1968,11842739051140),(1969,31332585639),(1970,14041897835146),(1971,34273574542),(1972,66942647),(1973,17486885510315),(1974,8142874722520726),(1975,61165731),(1976,10104245042033684),(1977,4902736579635454472),(1978,59091664),(1979,66974966),(1980,174873),(1981,24469058071),(1982,2236207379969595496098),(1983,2051487103507484191878),(1984,7933291039),(1985,25146769567),(1986,4421283068725254309),(1987,30253331089),(1990,59087513),(1991,4602202692570930850),(1994,12874882309805),(1995,16797136956100),(1996,31871062700),(1997,7754883347613836),(1998,16797136956052),(1999,2198555448270330287631),(2000,7473128781458061),(2001,8989294401258658),(2002,34282487967),(2004,215833),(2005,34154072750),(2006,2784860963090961),(2007,16035842445477),(2008,4277625690750802074),(2010,16042292241063),(2011,19252869607958),(2012,8989020060222626),(2013,7444104398663094806),(2014,8989225404423842),(2016,32945579709),(2017,66974903),(2018,8423450695245967),(2019,29711496882),(2020,34284598967),(2021,8811239547181722),(2023,5119331988141257753),(2024,64343732),(2028,64317603),(2029,1894291770786889143430),(2030,2114708356470792),(2031,1737170321802696613417),(2032,32677152940),(2033,8989219225161895),(2034,16248049867460),(2035,1659437721558722568),(2037,31870799048),(2038,38133316116),(2040,7508385767961233),(2042,5921439235773062),(2043,30254931657),(2044,15212150611629),(2045,1626381143147302636052),(2046,114883),(2047,2093475991198667276),(2049,7755433902163608),(2050,19657938711054),(2052,31863175867),(2053,14321487286926),(2054,7568867561991580686),(2057,25140472974),(2058,11839786261130),(2059,16245767606917),(2060,66972859),(2063,1948551218563944980),(2064,8847524772546700),(2065,8316453934678061),(2066,30256763552),(2067,5138402540597580826),(2068,34283536543),(2069,16243075664012),(2070,15695473642125),(2071,34279874190),(2072,15147331832453),(2073,8354461990884038),(2075,38401764895),(2077,974433967462144446370950),(2079,3500961729889246852),(2082,16864778488461),(2083,14595962014349),(2084,16995225774216),(2085,16454879106703),(2087,11839114910340),(2088,4259468213047351978),(2089,30254926005),(2090,8424486197076111),(2091,8597925937834525),(2092,3825679535355226653),(2093,16455422024878),(2094,3536461239548154380),(2096,242097246661044954162793476),(2097,1533938093599765516),(2098,10068163423644689),(2100,17548748612767),(2104,15692245060237),(2106,34290114223),(2107,8316454338644108),(2108,5922471102454409),(2109,16103756617357),(2110,22276404709925),(2111,16861684124292),(2112,62215845),(2115,11841933744778),(2116,8809037428513434),(2117,30256766665),(2118,8597929985130549),(2122,25140739726),(2123,8847524773337796),(2124,14785835651086396),(2125,16103756617349),(2126,8314525739932172),(2127,25279151761),(2129,15146924716692),(2130,4313690213694644879),(2131,3844292071432464516),(2132,10068167183053329),(2134,6626779440683053),(2136,8316453904472613),(2137,11422416409),(2139,3970782161124006538),(2140,4060605176832922758),(2142,7259957204163206),(2144,15490522110117),(2145,6626901952850463),(2146,14248461811354),(2147,30252810385),(2148,66974937),(2149,30251761809),(2150,15966585308808),(2152,6054435633689),(2154,23529861777),(2156,15147331820165),(2157,13353363513988),(2158,2887520679655385105),(2159,28642218644),(2160,7895964702025872),(2162,25144941216),(2163,59095193),(2164,29711496874),(2165,4403268670215775896),(2166,8529490094680212),(2167,7894171539812496),(2169,32946903732),(2170,14041762306692),(2171,27417975433),(2172,28103220877),(2173,17555470255266),(2174,7614145052117161),(2175,16310720352421),(2176,2309849961116699009165),(2177,34279878319),(2178,59087505),(2180,16448965925035),(2181,2309849960698873192589),(2184,28501960856),(2185,12392635386509),(2186,33216123572),(2187,1921854294323869284397),(2188,31871062573),(2190,13766353039497),(2191,8072368135432852),(2193,9997661137811994),(2194,3392910653373043239),(2195,14387649782409),(2196,28494080647),(2197,7297072978272909),(2198,11565311006345),(2199,2208609392785905769614),(2200,4185967232828887085),(2201,16447354001037),(2202,14038541081226),(2203,2253679091003568709677),(2204,2180937797416389269156),(2206,32140284588),(2211,30252806801),(2215,31856088719),(2216,14321487269511),(2217,3393052224650288779),(2218,31869458595),(2219,2180107440857894114828),(2220,29975465615),(2224,28367202957),(2225,10351839440555529),(2226,3176173276195987983),(2230,8315629300946988),(2231,28642218677),(2232,16243071416365),(2234,12530342776457),(2236,15828877659785),(2237,14588969297037),(2238,16317309628629),(2239,15829951401615),(2240,12392635386517),(2241,49378979),(2245,4257601499295926797),(2250,4902736167184380433),(2251,1847850863912619679785),(2252,2180758780640098328716),(2253,7048438627709449),(2255,1848031001423823249929),(2256,2994940296313369),(2259,6556824359492775),(2260,16310720088708),(2262,12390349482628),(2264,17273598859435),(2268,8529282855940756),(2269,41759374),(2272,6203865254613542),(2274,2189837474263777497224),(2275,12803069782666),(2276,14179604701327),(2278,14044990873741),(2280,7259957204163209),(2281,33730407566),(2284,31329723048),(2285,30253596825),(2287,30248091278),(2289,17552509595286),(2291,14592729737758),(2292,14595940194357),(2293,14180417068596),(2294,32808217109),(2295,8600408595733648),(2298,17548748608671),(2299,17486880005263),(2300,34291162799),(2301,30253593233),(2302,14038137638532),(2303,59091601),(2304,27418237485),(2306,34273575071),(2307,16868812356261),(2309,27418188301),(2310,11839114382980),(2311,6626366317419021),(2313,23129574037),(2315,16039741299332),(2318,30248103583)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24557,get4 s24557 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24557 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7a44b877a3a18106fcf624cd81be4d5424b0358a620924a9f0778a9e76942eb0ba88e50fec8aa0a643e786ca06218640eb0c483fa0f980e92d4c8b222d88c50f5c3d67de453b14e93fd2cfdaf26c4874e6a44b1f0b888e5010de4a010855a0af4b0b20a9a4e20d4aeb8e49d6d2b0caba8be9df52afd42651d84824e74ab728f82e5236c8da2be4a9f10c84361a94a9b3598da525ec8ba25e89f92a1c3820e1934929cc5ca63d48f723d885129bca7a39f4a5f2d69eda5484a5b0e5a11128cccc67da4a273678d99288e0327638e8a3ac40ff03f8531287cbee7db9ef22b64a1715c801211d41f742d81f62d583f1281d9fe6ca8ad26ce49e333f8b9678749b36719f3e716498b3b78eda2d5a3a525ce0322d5a025127c49e6ae496727189e22f7473b1858739256c2ae8b6493f3879cb124ce27201748df0b58a5d1ffcdce0b99f1d053cc0a05343b30c083820b38bee77e83b1091c0d629882451dbc4be6f9431b0c6931913bc482711431b0c694ed111e1ea185431b24c831a25687ea53a88de72883423aa831a7bb9d8e3a18e8a8ed876e13b8446229868687444ef13b94ce47f88de21da01224f476f0c6a3b6237a1962a2876e4098eb2874476f0d08d3e0c688de58084ee5338876804889628494ba05b945e1db8d261ff495b10494e924fcd8a757493353b88de7e494e90bfc7ea0bf48df237893253a48df53a949e0c68e9e21694ee1048b7e30c8bb27e19eee4d694863a087ea0c2888a3f2945d0c6c31a4c6482f1dc8615109c00e8fe431b13b94ce10991fe059831a23794ea1019d622cca3be588882e24f887630c8c3a229a1d28fb9e9a175990637b990924fc8761019d622d48b320c7a43a8ef83968628ab615386e62ec882a0fb834230b87722a88612185a1f287ba38920bd1fe5338807059893d0c6d29213b94ce10991fe0598a6e0c6943620193590c6c4ee533842647f8a6e20b816623794ea25994be25694de2a0a1160c68971261ca8230e480706d880670843cf22483cd25cc4ee5338dae0698d8a663482f10991fe25c891e20b935925cc8de10991fe13b94ce53b8967763935a37393fa536442753a88de13b94ee10594ce80c84262cb86fa30e8a1236b828605b8d8a641442722988720d08425256df5a4d748df53a88de24cd62253b49030d08d3d238cbb286448df527885a24c84ee53388e247f96aa3ce91e623784ee533885a24c88e247f96aa3ce94ee3a78bf653a98527e18dba2ec895a240a116536495b2968b15238d4ee21694ea13b94ce105a19623494ba256935a5368d8a29a88e22a29b626cb887e36b495b2fd897e3038e9e4d688de5218f5622296422c7493f36b81a684e8a1124cc3820e1934524ad74a2a949272f48bd620c492300f9f8513bc4ee7c694e913bc4ee53a8c022489ca253b492313b94ea86391fe76294ee588890113bd4ea101935a4a494ea24894ee4c6838213b492353b94ea10591fe1019d8a240d49e4a4931a52e935a2da80d620b890252188de3d69f524f393ae1f988e1240ce8e614a0ea36e94da06e8a722418a26408902a3fd8f1e24f8e2e09144ef0c0841647f8eaa7bb9d8a2cb8e8252e96662da84ee53648ff177897123dd866092482f52e882e50d48e35219f0251748df521a06e4d648530e18851234ce8e7bb87d600f48cb2219741231ca4a0b948c33278d9e82848ab0609fb521ec9da189486f7e58dd9211ce9e79a483b0b2900520bca7206da32a201d4ae80248032018801203c80e20b9bea173992120bc5c61729979203d9926ff85c2749480b18986128be9bb1201dde21ea48038189e565ef8fa11ffcd9261c47fb3dea0f90d8c03a00683620bb47f755689da7ba47d366d8762667478f10e842e1cf47871e1878e16a85ae661478f89b9cc11e1dbf66f385b664b47836bb9ab21609b111dbc7ee4e49d864e893ae4af8382831475b718876e16487591dbc76e6f9477f1d89ca5142d8ce1429a1d194dc8619499c11dbdc621619bc11d6dc7a1609cb11d0c7421d6859216a9acd1d6da921619a8d1d0da9a6b585826bd473b28487335a087321ce858616e9ba91cedbca1689b951ccd68285885c65cb47271479381163c58e28447231c89e391c7c13e15d471b2f99e9d0ebc3820c09dfa0eb47171c584ce132981d1c5d81213899391c4d81664c84d2658458f649858e1c4858a8ab47131639c8216d9949163c5ba16f858e65041ab00b801606a454b1529a1d1c3c6427044603180846e01b82951c1c2ca2e346e381f89751aeca6a22f89b1193c15e18a4633363863e18c9b0918fcd8e6b946331609aad18ac62a6c39aae16b990518ada928c598ed0abd9120ab45ef71b995216f9c99155c58e66645537c29f2d0abc2ae15485ca75f4553645859a64f454b0ad858e68b454300b8016066453f0049c55145c13e7b2450b1629a19122cce6838444b01b846d107c72a1c98c8600b85750fdc59a69542b768f9a3a16c9a19095c89a77441cf6da9b5a2499b61) (ReplayFast.packedGroup 6 0x70e494f049809a094805301484ce1329899094ccd20948e0e19bd5b6172e1f653c44d337b9cbd0d4d6f603d42937499b663ae9d2d09ec3526bd409b32c8e5a6ee40470268045049d3b617281261be84d20a48b463bc412717294f222881261348f763d28ef227e827a196866e50e44d317294f22288f4a38384d119bc6e619b45cb53c8126188894e1bc86fa28489a21729439253cf06049862253c88a23c38ef63de8e9a7868d3e3db894e280899a2af4f7b1f89ed28968de13ddde1a3838ee5134c4d26ae4f7328183193dbdc3a3879c313d8cf622844f6711c846e319a1353d8c8a229c4eff2ec9e29366cbb281044d36cc84d260f412704985d6366827e09d86f23488c664ce8efe4ed4d9b4ed812676d806604f85d68438f05049c12609f86fa36641273d885f61b98f660198f6e402a1ee8e899be7af8a760ff81ca0498e993dbcf621b9865a50e4f6b2288e993d9cf6217d8f0622881c93d8cec62844d833609c393b8cefa28449172aa89162ab45cb3b8952e1724f4b3c78ede3a281213c3cf0e3c74ef71a18f1e3b98ef64ed4f33345966e3cc84ad3cddafe614a2e93ccc0227b48de119bd8ea28445cb19b85c93a8cd2a3a84f1f2978f1d3c8d79637b979d3c7dd2637b9d293c3cee63bdde1a3bd4ea37638ea1231cc9222d87fe2314a5f37e8e1274c449b6148499254d3b619887cf5e98e3a25480ba1f38a5d35ccd7235bcd165448de612b8e8e02f9eee2f48d6e8974f0b09d80665d54d7333f8dde3759f5635ca0167884f072288eff6ae983e1309a993bec8a28114ef73bd8dee6fb9c3a130989d3bddc3e6fc84c26284ef33bc9d1a3849d153bcce1e38a9d253b9cee67478dee7464ee73818e1e74c4eaf260a2a1166dbf21669c85198ceae74a99da19d9d01196c662196466f19b8ee53b3cece7494eef7459be613798953a6da9a6ae84c66cc466319899ba19599c1198c66e1989c11196d9ce70b865a71d499f3a69d19266c99a746899e65f4eaf3ab84de628982619d98913abdbf266d86766f8404f3ab804d172d9de63185ca66d4ee76f89d06172996d3b8dd8e8d88ed9268c9a270e4ecf6fa859a71f4eaf3ab84c613498593b1c8a28b84eaf6fa989a1309c35199ceae1999c3e1959c853abdc76742865e70b46731488c1e6148ede2cb9cf9199c6721999c113a8cd7a3b6499f2679d11268d9361729b85188c622561499b74389a226699713a6dc7a1669be5200cb6e2004e7f6d98d41396c4c26204e3f3849cb5310cc426554b5b08999c50d4c3720d48b59094c42e10d805d075c9221fc418b815805e04f8d7624ca26680c8eaa22987e62cb8b4e3438e860d087ee3ac81d60a0818a09482ee28f8bae7a841d72cb81d65998ae9075cd0e2ce8b563aa8c1e106a1de83481d65b18c0689a4e3338c84be1339be938cdb861369c35389ded244a4e1b3888e367464e0f3349e1d380ce2238b9d2537fd97208699d1366e2e2284470f008857118dc636670862e66e4643086864264d463718d870d08ec23a08b9975352cd4a625822a609465319499a52cac06e53d4a6f1e5975102dca6e2ca966502bc1fe02b80b5039c416229404701180e5001c00655b461f366981a0869825163c61e1634d9b088822e6314d9313884ca70d40af02b81fd360ceba7104653088983d18ec65218e86366784d6700f8ed9356c5b27494d570a088a5354cd5261684e26fa4d5313684d66264cb332c84d612f986d231c8b22314d4f24b9a75352c23a08899d5351ce223829d31350ceba7304d3735785da1a197de0558eaa7d58da527ec5d21a1870109ec2921a48a2e081412709d80661a480a24029ebe66f827a049894e59789822ed89f934ac68635d8d23175a0f514ac52a342867e8bc4d130a185fe069427b019827a42f451333785fa1444cfb336a05933dc06e0b64cf328ba095261cb7a2614cc347480de46541c332f9172070916132fc1b606e92d932bd2e236f931514ed4a214e9439002cd8e0024cab3638d8a4fa4ba363298fe2b4990d152d9f667a85b268343f731a9fc10adc54a0ad85820fd497b2ac8ada25e8ba10bbc2ee8d69c4d329c9267734ca316b9a9929cdb3629c9a99043c0660434c870b399fd320c57e2204c5f2a2998e8239d39316dbf266085967214c573659ffd314dee28024c4f0b38319302ceae3024c4b1be887684f41731538171308ce9e52a486f10188a50f9e1e60f941d776b886e30881d50fec03e7bb41db2608a7e07683f9311dc7e740865670d4c4362082166714c3f0698c068804c2f0b981e20fc4c1b09a8d312fdcbee2fd94cd302defa20d4bc703580da4904b7703580da48c47bb22287b9263cbc6263451717a85152b6cbee2b64b1f2dd8b1d2f5c07e90b426f1a4826e7e24bbf2b299011eece9e1ee498f2eb898d1acd6be1ac4ba7219985d2e3cce690343d32fe83d12c5cfde8b282226034aeb2ff8b6e189861604fa16d1e9e1be1e98aed080c2f22ba95460804a572958b152e2c796)) (q (ReplayFast.packedGroup 6 0x7ec83d501cc00e01194f237382fe0b980524ed807286683d5143c00e01194f20bf88a63738d5e3688aa6337828e02680724ed42ff37382e63578cc689e9e7e0f589e626f42377f58a362dca1f908adc3271e865673f421f0878e3638a9cb5087dcb238b9d1504ac22a04a821d08cc8b222d8ab508ac22a6314047003804635a94f208d9d8e5ed85e63b78eda2cb8e8a2ec823a1f987ee0d08a8e8be823108ed3b67ae8099087d9c60879cb108dd4f2003804635a85da7cc82363379d8e15d856e1bb86f23b693b601382fe89642378a78b5208cc43687d422b655822a65d418b228812104ac23608699d5023c08e04a9cb208e989504ac23208d9881023d95608e9819014c0520239c15011c50e011812a1aa943a13485ca062412b14386aa50e92021b38189011c50e011812a72f8dfa72d412b3828e2e74a408f014870d011c50e0238746011851e0039eba34f9b8a2a4865d011c63a1d18212143800e0238cde10b9c167169cbe0629882199995604a876e12e85468b1857e3e28f02011891e7f58c767cc476f56da1f5199c08e199800d1d1c08e147850e003808e337842e56da1f64ed92061db86c61d1476f06287471aa943d1c3cd9261b4677134861e46e463b143863919bd8da65c8ad2661463b1aa8639199c60a1c945cb0979125143c08e143800e02385fa337842e11d801e172465f199865d14dc4d250e408f02380be14d46673818e3672f465f3829d1d14dc63a1aa8536199943918ec66650f45371bb808d13cce2a3819d29023c08e4ed429322884ad094dbea65e859671f412f2798d11023c292024808e0948292024808e019800e02986aa026808e5fd9ede7ae9e1a13c8d0604b9b72568973a5e68a4646c44f37ae8d3e2578d0112be41e63d435b0bd8f710a4cf6a0038cc67b7866d094c2721d19a99062dc16716865e72f412f72c876e70c409b38c9c168929cb5023c09a32c9c15017c0aa0d687e20de9efd003c08e003805e094829234584f214d40bb3909751017c00e815805e02e808e53c812e1fb87de1f9834600f84ae062805e00f84ae7638ed224ca34e3468e8631984b61178e721cf44af1a68ed904bc43212b812e61486964ed88a63b78eda7948b5209c82822cb8d1a7d185de14a44af04b9d8e614905d02ec08e00380ba163a05653c82520a484f204bc69a3cc40bb02380ba13a94f204b80ba003808e017869a062435718e89b104bc0ba53c80bf3b687e600f40bb003808e19d8d16544870e379812e12b80be02e87ce7b38e8e8f188a61068b220d547cf0238676345870e12b8426544800e25382911c3c08e19d800e1a6805e383829119cc67253c4677003825118dc0aa3109fe917dc36e83c452b3549bba62084de72d44ff2628eda0bf8419139d3b6481943e1b19cbe671867672a427f352899a620421738983bd048c93e60f400f00384f6023400f023800e19f84e6023800e19f82161be81227b18f1d085c27e5e49796023800e777867e1c085d63c7997e419852a5e999de62782163b991b6254891509fc08e003867e09f84e7345832f3cc9ed509fcf1e09f86fa023800e19f97a64198dee3c88ee65e687ce245427f023800e3c7867e7b181233188c661c384ad003c08e048827e18884e6345868e37984ae003802a10c94f23fc8e8e7bb846600f400f023827e18884e6048868e34584ae003832e379442318d95ad048c1223c7432f1f5846d048c27e188808e342812109fc4fe09f808e13d84fe23385f66fb857e02384223459afe1a384ae62784260cb89922809d2627684de3539d11108c4fe23385f66fb808e2d69d2610886e6137989e5428c431f8a2e92d6c4fe74c9c82233808e41999de19a86e650e44ff13f8e122289b31280cd1612b8d6e3ab8ddd233c08e280868e2334abf3cd94f1280c4fe3c748cf13d870113fc08e233832f13f90661a38de65e9832e02f8d720a18426253a3b28f1494f7d58dde7659e21233c08e13f8ec628486e638e863761494f1049c00e906408f253808e8158a02049461f1878c41023c08e2538d562538635023c94e0a48126147894e049805e0d087ee1f98aba2af808e301819618d89c623394f2307803e0628bde373a35a8704b476ee87fa72b48cf35994f1082c8ce082408f017813e067807e01d86362ab8aa60238b722ec8afa53ca22a3b4a3f20624abf04f81a6066a02a301807e0239d662bf45e304f85e28434a031478291266cb5a72c46531949af5253c126253899a14386f63d8499b1bd813e3a894f1253c12614386f63b8427f09f9b3524fd8f608599a518dce1a24f9cb9134c6364f7427b5cf973a09e42933808e3e72e412704993b5094cd461349cb9049c1262538252705829238c9b663604293094812670e9c1637d9c3e3ae8cfe7ab9c41094c94e049825226684ce0a48e31266dcba72d8e7e89242530498252253812626684be3889bed266dcba2668d41268c57e066499b72e9e1a72c8cca7878df272f494f049894e7058e22) (ReplayFast.packedGroup 6 0x2fb807102cd2d21b6917502ad34e0359189029c2ce5b7407301c9f9d028d1c24cf944e401945901ccf423d3903625e405f2fc94cd014c1620eb404f01380d2036927d013d1ee011c0de456402b8cd923d003cbc64e54007011802a001868a017800613d8045001c04600a800e013805201c9e1631895ae54480b2229825e5a6814600186361f887c20248206046a2b276f8a7620c9f8e2f29df5001cd1a3478c6235f806e17c8b2a7009756029837209e817e0018e9101cc052011802a013869602c88a6097835e17d8091014c04600a804e54480b200380720148d7e53c93b6614959a14a4073011802a013805f5448421014c04600a804e544843200386960248cde53c98520f58c7e8bf404f014804600a80b2013805e85e800e1f784b634783be28e9b89017c02a014825a01185060874053014804e00a8046003809276f94f20859d8d013c046125849200a86a210c800e1f987ee0d08aba53c8c1e3b78eda2cb8b562d38bb22f48bda2a3a2fa393402b0138046017802a13e8abd00ac046013805e01ca2f2345a2ea00a985213940730118502013c05e013804619c804e017802a00380a2480870217f8071028d67a48080a24ed404f01184f6017802a00380aa549804e0d591ba50f84fe194404f00380aa00a8d5e480827e279804e3689e7e336978e2dc834102ac61e00a920101cc18a187405f02a807200a86e61bb80be03f80463c2950a2e0800e06989f227989622cd8b4201740ff01180aa02f800e14486e6284867e0a440bf02a86ee1b980461a380720038dae02f8d7e27993b613c8eed02fc0aa00a818a48040ab03f802a01194f202f88a617d84fe02a869a57d80921f88b2903fc04614080bf00a800e48094f209f861e279a05e2a940a31878d7e14a40730038072504804501cc506011404f2798aad00ac00e011802a01c804e09d80be7a98d7e02880fe4ed866250f40bf1bc804f0038072013952602f835650e40bf013800e00a807235f8046345a2f202f852a4ed404f003802a01c94f20139d8e477404f0038d7e01388a64ed827214a40bf3459eb901cc07200a804600380be53c80ff1488c1e1be86f2614849a12a8bb22f68c622a640bf01c802a011867201c8b5200a804610c800e53c98520f58c623378cc64ed84b202a852901cc046003802a01c80a33458d5e1a38dd632d86fa35b8a7e36b4073011802a0238092345800e01c88a60429d961028a7e88e8299023cd161a6832d01cc00e143809100ac04613d8029015d9c216599b500ad4f202f8046003850213a85063458d5e10c87e61fb83461f7805637684b6009802a07697e267e872e117873d015c0461a680922298282087405313a8045013cd5e79f819289e4047003804601c80520138d2a17f980689e89e650e8c4638a8229013c04e0148072011800e015870217e93b659e8f69015c05201c94f2003804635786f636b8da63188cb6260943a02380563018341023cc1e28b89de1968d368848b3a80c404f0148072003804635786fe1be808e0288dae89e8da63188cb626080fe015827601393b503fc0521be800e36b804601c8d5e3698c6232d898289e80a253c808e1bf8bb24ed9eee0138b4e0988a3d028c0521be807200380463578dae3698a7e82d408f1be8d5e78d40530238052003812a011409b15083a1023c09a014807253c8046003943a06b920203f81ea0d08aba301808e27c821e3578cfe08d8dd9023c092023912a54b814a0288eaa05c923a22983da7e541eb0038d5e3378da6182851a02341af35781ae1f983422ae8c060808436549820a229823236781e908cc3fa09782327dc420b30185320a68cfe0829f3682542031348092093819289e853106bcd5e10b8cde36984561fb83420fe8b2e2a39f7104ad67a08740ff134952604a409b014821e00380463579e7d014c07200380460d880fe22993b602680520a3836e33d40ff08e800e01194f201c836235784ba03f899227589e627783422b28aba080853202481ae50e920207a857e2d18dfe19087fa66d42030d087ee1f9851a840867628b9f8a080a1c10a3e10214d40ff08e800e01180720d88d5e2aba0aa1f987ee0d08b720a3853203f894a36897e250ea1e68be84d22be8bb20bc82ee378428f14682fd08ec00e01180720d8854608e809a4ed423b15180460038d5e01c823a29f8dda31e8c6227789d60d89e628408a6e50e8afe0c6828e5bb454753c80460038d5e01c823a29f8dda34387e60fe428f38b9c3618b9c7d08ec00e0118072357828e003804653c80720d88dc6151823a003850e0114547143a24e14c450f3578cde36843633578cfe7f58dda28b9d9679f42ff36a9b6e42286750a3db8a376407353c800e0118dce372810a01c86ee1b9a27a3da93b501cc00e01194f201c821e2298dce0b98cc60f5967a1f983467ec83621e3407353c88a600380463738dca042850e01c89de0a38aaa08e89560bf410b357842e33781090bfc2e61f983428bea3de))) (q (q (ReplayFast.packedGroup 6 0x286962205f8876058933e4d388de4d54163362816206482d608494927c09471064d44e4de945a3498935058c16250b417f21080a2017800a02a80e205b8d8a28680b21fb8d3e8fd8a4e7c3a3fe39d831a2208dae763889636e817e3999ce238b9d4105fd44e06e945902cc05e02a80e202c416f00f9f868ff831a2ac8bf62869622515935252c947a8f482d62d8830a4758ade4a1902e7c394ca7dd8e827bb40e300280aa8ff831a28684160179622028887221f80e21fa8a123658a1236b8a862fd816e05f8ab249f819222f8a6a31740e300280aa8ff831a017962202888424d483b21fa928502ac05e588800a028884202a960a8738b7e1048bf62ec8c3a1f881b603881a621d81ae46291c24769f0247241af36281665888a86293831a2ac820a8f381ae7ff8a824d3420b05996222a18a4e75a83b65208f462a0a3f23c6901670886ba50841a706980e306d80aa1048b7e30e8a4e01787e2002960a0c696220288842515935251e821e7c08a82525887603841b71fa80a906bd3560829349038c0e24d440ab09580a9038d1fa53280e24fb40ab01780aa21f81ae069c0a200281a636b8a1205b8d8e226990506bc00a0c680a22fd805e58888424d483824a182ce06b820677180c606c8f4240d8ada22e82162429df237381b5085c00a0c680a221f884201796224d492860e09dc63ce91e606b8bf60b38206085822208991f906dc3822fd82ce0819dc63d09f5247e830206d988a507422347e80e2532421f0e0945661794b1085d32e4f891a64969249064d2724a2927e3a78d9629489b5058ce665168162513400b002821601780a28ff831a2ac8a1a00f9f8658880b28739f0e2f8930e4c28b6222f92aa304821e4bd9312362a0320c28e8206440b38ff80a9002c05e00280b2085803e7e19622087d2ee4aa93067c092f502cc8764b4400b085857e22080a215f81a6804800a02c889e06241bb22f8be606e421722682368659dd2087821601788720c6822240c8a8a2eca19230e423b2388c3508dc0a221f889a0028dae069818a2844223088930508ccc124c6920e4c4930a2ac8be62d9830222f819108acb4e2cb88fd088d30a0589311087d2aa588805d085c0a24c342135ada03e40d8b9a84c420b3a789b5081c38231442033a783863ba419325f8906294904240489a9017c2024c8805e8ff831a0288bf62868842064820a4a7a3f629381ea531871a40d90860848a1221d8205084c16e315420b06481db1fa929d064c2024c8805e8ff831a0288bf6210833207681ea32e91d640d93664218192081cc223628ec9076c2020289322017a3fe2fd831a286884221f8a1205b82ce53188be07696b62e7903a4058d9626e405f0179205076c8be0b38ada7688b9106ec90657941931019dd290ea221058c97e2b5405f09580a2210805e4c8831a2ac81da104820206e8e7606488763088206058860e8238f5e2a181ea6de9b5e5aa9656265a04d058c2064c881ba080816607684120c680a239d81623ae990d081d322210820207684122618f5e4d99d6a53941934c8820207684120288191080c0a253541db4c8831a02881ba0bd8e760768202081929e0b39a1286e8eba1839a0d081c19207642034c880a206e81da059831a0848842101889e08081a621d8a865aa8f4240d929e1139469080ce760bd82024988e660b598e1080ce760b383aa63898d63cea3ce47981ae088a009076ce760bd831a4a194568f482ce2d98b1268484064d441bb4c880a221f94d622681930848805058ce76643990639988f282e944d038c1ba0e081623c58241028df1a88280a1035d2ee85992a9028c0a23008a7a2268c35028cc0276280d6028928a49f915a4a79622489838229888422fe819200f92627e19eee2e9926a3a1831a0c280e283282c27b8419321c887e49c924e0f48f3a4798b1a81b848502ac03e7e1a221028c0d621081da58880a246282560ec8319028c25607696220359d8a0c680a20b39d8a21088722a19dc63d09f5202a94b64d5830262240ab21088722a19dc63ce91e621f8bee762925a4d380aa4d293322988191076c1da53941af0e0830206b41db0359d8a07692067748406080887221f8a864d994020f48f5249642034d9946a20e94c5076d206035831a0b39d8a0768e760bd80a21019a1207ace6651a40a30b3884202841db0c682ce210887e28481620ea8f463c694c61b68249028c0a2113903e3d39dc60ea83822a1816221d9331035d20e76288424c291764c48b6a0358c0e29889064c896224aa830206e900680682c23fd893a22e955a0c68ab20b48ace2b487c64bb8e8221c887e2c693064b48f1241f8e9e091823e16f8ec9064c6da064405f2fa805d065e15252b819506bcb6677182ce0ce41972999ee5064c16223d417f0b3817e68340b34b481a602ca416659418b905990505fdf42641414706588e904acb660b3833a7f6410b73d9b221d89a9503fd83a6c184de6a440bf0c786e101cc8421e9831a) (ReplayFast.packedGroup 6 0x682406377484aa018929e45e80d260f8ebe613417702580fa8729dd20c681ca00987ea05d93224a782ce55a99ed05dc09603ea1ca072802602e88763aa9ca280c8eda0788c027e3a1d22cb8e8a7a19e9a30e8cf23ac9d9a34f8176127412334f917604881773af8ec27039d4213798b5025c0fa8729dd20c680261fa88768c180ba0eea25a48e9d8a261a04a2de82e62ec9f8e8748c3a0789e861dc855e7a69e1a0258cee05393664a7830205d8a1e0b383ae4f49a0e269826905dcdde070917a05d99b1053df7280c402703e8c1602e88761fc8b7e009820687281ca582a1ce8ed9f1a0c68baa2eb9f8e8749cfa1759e9a174814e0d3836671c81f225084524918dfa6b1417732f99e5053ce768ed8b7e05d96e60df83160c381fa1cb911a1149246292936605382328f5417739d923a78680964d9814e08d81761cb845209082722ef92ed090ce6675142374d98e76261848e08c92ee2818ebe09e423382b8cbe7518ebe1f4414f39d9dca472814e46e42070e7802e08d411331a872d009cb7e02e88763aa9ca280c88a63b6a3b62eb9f8e8748b563a296c607c826e0df80260058eb2764811107cce5271c416f07288a5053c89213b40fb03e94f1051e2ea4ee40fb02e88763aa80227b4820658083968348a5a09193b631289ae1fc877a1dd877203e816e09040fb80c82060e58eaa25c8b3a3b68c1e0538eaa7b480ba08196021fc81e221da0d21dc87760e58a5a26b897231293b680c8b5675882468fa8e8a2d38b3a2cb8eda2888cf207c9f9603e8146414420780c8e863a28e822d38b2e3aa8eda7b48876008a30602e820615386e63738dc21ff8b0a22982e655384661fa81b6095815e0a386ea0c68282361a0660b492aa08c930d0b4d3620eb92950a9c7921e587727e39f39081ceaa7b480ba7f1a0323a082061be93b609793625229a2250e425f09792a9081c0ba7b482a61faa0323a0841a081943a4c7936268894890a9c8760a6c0064c78866518425f4bd81be4b7402300d8022004802e09742074c9936e081937d051c3ba0a682d903eceaa21d95b603e8146097429b23589610a4c0fe13684d6611428f10995f681d427710288a5091c8a23b5424321d90520ee8b728b780f62be41b71b981b505bc16e34f4207224800106fc892120a38102ec2060d081be1fb87e61f78876392882a153855e02e9321081d31e06fc1be1bd87ee0d187e61f7834221d88a60918e4a101882a153855e4d980bb2db8a8e2ff88768c186f63aa82763b6a0327e88dda02e827e7dc41bf0e083c21fb83461f987de0d0887609094f24a7a3fe39282ca20a89261538bfa219a1a241b82062da8f3a06c94c64799d9206f824d090c8768c186f63aa8eda80c8b2e3a28e862a38b0a153855e3ac8c9e116824209fcbfe8ff96668be8ae909eda126ce83a664342778759e3a021424b85b880903dc0f623b807e09240f706780f6336824909cd37a349944d06dc0721539f2a7fc877a1dd87727ce8afe18586122dc81b509ad42a224947d098c912306896d097e3065f1416f2dc87e601c80fa318826a36d80fa7ab816d092c612189855e36841e70b981e609241770098175095c072230424f4729d5a46e424b31b88c5078c0721c84147367a02e05140f7111862503ac3fe0c483f25978bda3b683be7bb8e8a7d283920e3960286a81e21fb8c2e85293b62788c6632380f603a9e6209286fa414424b06e8201091c876090c866001423f2cb8e867a8423715683ed088d26a221925d080c64a001417f1b3817d04ecbfa080409b04e8099087c8fa02540ab17580a9085cbfe200421301c8c81082c00a21b41f72ee898d077c0721eb41bb01c888106dc9f233e41af01ca2c1069c07218041931c58711062c2a68f7417f1b79229058c86a001412b002931d038c9ee273407301c80df00294f101cc7ea01c40b36959cce2b49ce1028c5ae6ac4073002931e21f8a1202c887200294a201c80a23a7838621f8bfa21c800a210a2463ce91e60379362752a06e50e80e252240df10080dd038d8528818dba29594e101cc87200294a2028800a01c94d1037e40a34e948a06c81de078943a14e94e21b088ca2218dbe19e8fd901cc00a44c913a3a7889a01c831a037943a752818a4d840df05f878a05840732268e9e0e1800a2109dc63ce8fd201c943a75288ca038936101cc87e00280721f986b24d84073002913205f83023048e9e0e18842771812a8d08f42031888a40d948a2b68e8e22e9eee2ec807253080de1f693b501cca9201c8cc625a418b86d9f4a0ba417f29082e60f5416f2dc88d9058cc0688f40e39029489028c87e284889a02880b30029295028c00a028920102ac13e3a840a32fe887200280a234ea40a06c94a25228e9e2148f3a3d18fd23c688ca090943a29981f653840a321c800a4d88a8652888560f4943a3ce91e681b925a522a206538405f3638189002c0aa02ca3f6293805e1fb9f0e21080a200280e205b803e7e1a3fe0c68bf6)) (q (ReplayFast.packedGroup 6 0x887e27c680ba15e97e21ca40a72289dd20c6800a00888d239d8e56029885a02ec57a17683c5029d44a2198e666ce406b0298026010800a12e80222fe806a1f5920652a838621680ba0349fce0b082ce0c69eea5569e9278180c267e8ae902ec7e24a7406b0098bfa0298042002802202e80d6047838621681da0349fce0b082ce0c68b6e2ff9eea8299e9201a8796030821e2ba852a2519b8d047c02202994a9035c0a648140bb12e87f210480ba52a885a00286de6bd40bb104800a476885a5828e767729b39029c04223480ba12e800a2298412075962200980222fe80a64d2838621680d604780d27f382c2313800a2db8bfe7baa0a67a4806a22b87960f580c200c8249047c00a229841248940d75889189029c0262fe804223480ba12e800a229841207596220e080d6216811e048926a7bd910e44480d202983d67f3831a39aa3d9048c85a222a06e72a8f563cf8fd6608884608b821a11898920b699cd047c8d247280d6009885a01084ba00288a610481d6222a06e0488f560c68f3e3f59fda21182c22e240d7008804223480ba12e800a2298412075802603581c20c68b6e7baa0a622b91160f5846639a827e06240d700288a6104927102ec0ba010802600887ea588800a035885a047817272a816605d831905cc7ea047885a0e18bfa588800a30584ba05c81760c68aba2db9eea8299cfa08880d27f382c27a487968cb894a251852905dd2267bd80a505cd182221917d047c85a1fa800a12e811e72a81660c6a34205f8121059c00a5df8c1612e8b6e7baa0a673e9c2e132989225283b9048e342456411f223888a50340ff00288a5035d62230584ba03e831a2ae8b6e73e934a0e080d603f946e0f28f5a7d4927250593ce2c387bd03fd1c606f91ad035c0d651b40fb51b934a035811e49c40d7224941502ec4ba01080ba1fc4027010802200988a21b99322774831a00296224c191764b792aa2238b4a48387ea1f892ee395a1864bd4027009932102ec00a10488a5009c04200284ba008962200988a610481d61f593064bd90c6430917648392aa0f580d21b781962228c6211998864c4951a0b1a32d009c04212e802200987d603592f64b79176120888602e40d70089305009c00a30584ba24887f22dfa1ce2ea9cfa00993064bb92f64b7884e7ef4043008804222580bf02f931d010c0224c780421f587e2035404353c931e008804201c80bf001885a5284043010931e00880965228006480889a00f9eee3a18e823b68dca8fc82e60088e5612e87f26f694a2518913253887ba0f586de2999362727a3760c780be82a81ee1a7846a0618a2618640f73b098b5010c02201087d61f8931e035c92248194a60e19466048929902ec6c6706905e37995ae7179cc619a99c9010c02201084ba53c943a522848202e91aa70640bb522943a22194a102bc006025c866511406303f829260c84e26aa40431b286de46d40271b286de458402301880261b980fa082802221d8026153882a1b980fa02e809603d87d65d387ca1f086a606ca2a602b831a4a78b6603580420b3933e0cf9d7a80240f7025802221d8026153882a1b980ba1fc81b61dc831a184815e039c0e64a740af3058aba2db9eea28b80ad039d3660eb9321025c876009854e874a1ce03e40230098876153a1d21b9a30603e80ba5888eaa149a3f27e4a1ce80c8eda00887f20b98e8637087fe095828e553402700980fa101887605b802603e840675883262cca3be02e960221d80961be8c3230e9f8e87482ba17681722a0811a0139849025c02603e84068724027009806321d80fa1be80e5009c0fa02e80267e493be009806202580f605980fa7e49365059c0fa0e09f921f5946a048cbfa219842903dc02603e9f92481409700980fa7e49321018c0fa00987e27e4929d010c31a0bda0b1009c04203e802610480ba1fc80f60c680960f78061025c02603e841202e87f203d831a01080964c8812203482ce0cd8f2e76a8cba05d9365048c0fa104929d025d15e025917903dc8a203e8c1621d8b6e2ff9eea82982a603080f62ba839e2b040c32758879025c2ce2d9918e0e0833e3ca91e60934043072802680c8e8a2cb88763aa80223b680fa10480ba1fc88a20489666010919e02580c20c68bfe0929fee08540c34c983020e0832a4e84097484922a48b83ce48d404380c8b2e1fc8eaa3b68e8a04896663a18b4e2d581e20089fc68c180967e28a820468d3e03090521dc8462010819e43b819207e816644841fb42781be42541cb02e92be00988a202e8eaa7f1825d048ceb2376882a357882d025e30630a97622eb8bb67e3a1d230287723ac8a3e48e85de41440634af93664f4929d009c0fa02e887600987ea87281ca774831a02580621dd879a8949f8e20aa04a7288c3615685d6176a17204893664a781c378481773af83b1048c11a04840971dc85d220a406302580fa8729dd20c681ca00987ea02e887605d8de638e9d8e018929e0b3982a67a84de) (ReplayFast.packedGroup 6 0x3bd322105800a0088a1221aa2e1010c7ee01092be1fa80ee8ff8e760c680228a38dae0028042284937a2178e663639d3503bc0424ed406331ca2a9010c0420088dae8a38061010c042018c06203b40430408062010840a0088a128fd8286048410301880421bc84ba1028022284810201e87ea87f8f6663a410300884ba1fa846d03cc0f26ff859272440f317185a26e940ef00882024c740c334994c1018c896010c27600294f200780421fa80220fda1e612ea1fe09d8186006803e3b69eee3578b2e7dc80860c6818a0088a121108e661b59bcd010c27600287ea53c803e0088a1209d840a1fa87e20108062062844200294f20ab818603c84ba3b69eee0238e864148366681a3720c682d64c7406310287ea09d8042008800a06184ba775879e1128d9a82481c9010c01e12e8062040900a03b827606181820638fb600887ea1f8800a0068a1206e818a792844206f881601080c21a99439018c40a1fa827606184ba3ed80221f8800a01880f3007801a12e9f5e34f8b820408a927f882a203c81c222a83762b1830e50c8d0234c8cce08a8106072deee53c41c70719bea3569cb5071c1c616a85c673441c76ff85ba6f141c37ae84a234f890e27c89e655d404301095f61ab41bf00783660d441b7301a1e62bf419f84a9ab60f89d61064dbae170994d048c12229c418706180720028192339819e53c81a3007801a692814d067c89a0618192047802201c848a28488960998197008a0fe00480726928575064c172064889a061802201c9e8e00281960d094f25e08af9065c072002802211294f280ca0920754193226818601c800a00889ea1e78c6a05c94f2248803e80c9d8e7558b2e064883e145952e225851a2c5829648041930208bb60e680a60be4187061818b01c800a518418700294f2061800a225811e0088a12226864e32a8172225811e0088a1264186321458816152874a6c7418705c818676380722488896047889a0088a1218c8816283820d061c0720028922522417f0088a12225889a18c4177226862905cc02206e411f0088dad00ec89a00cc022047401b006800a44c401b325842e00e801a31c843a43f817200c88a2774847a39e873d05cc02228490fe016c86200140330088a12323843610b801a00c8c7285687320168db105acc622e541072eca12d010c7ee12940371709ba5007c01e22b8c8a3248c9a00d8c7e31b8022369905a0028b6e8ff8bfe86095a685b8041007c01e0088a123638c8a31b8da67fe82e622b8c7e05a8a8a041841634b81ce447416b7fe95a64488022284800a8e690a205a8ebe65f401f0079ffa3228c6e448802236995a5016e20a066401f31b89923228da27fe800a3248e6e0b9801e22d88b200d802228490de74d805a15c9c9a161859e738999a89581a1016cc6e2648c8a3689ffa326805a0799571016c0222649ffa0028c6e007a39a016804105bc2b66e687525c2405b016847d03ec0fa8b840432848c8a00d8622646804215c41676ed9bce1d49a1d056c9e6791413b71284c262a413317aa0f5048c12217185c2641412363985ce6ab411f284889638540ff3be873103ec40e161863d03adcca6948ad273640d703585aa1719b09035da9216e9aad033c6821c040cb63b98f616a98e5030c6be6ef9b961959b7d02ed91a7b0873102bddd61ea40a77a38551021cc068be406b90792fa12b40431a186822d4400f00391a1009cc067994023009806a0d0a3fe008804222687e602b931d010c02601a83428ff87ee0d187e61f784ba1be802201080a602e94f27d2a05234e803e2a3a0062a781c60c78eda7bba1b637880863a183e502ed4a252287064d840a7009806a0d0a3fe4c7406b009806a1be809710580fd01ad4f201a807200880bd01ac9224c7806a1fc80ea009406b008948a00f9eee51894a24d88e821ee402701a80260d09eea1fb87e61f7809600880a6523402700993be0098096234937d025c06a02e83427ba87ee0d187e61ec8096002802239280a652a884a1c29ce62229dd2101936502ec0264ef806a00996224c980c2032833202e809601a800a009888a4f4831a77488a2048919d032c02603087ea48f40c301a87b200280261fc841205b40bb00880264e2409702580ba1f792f502ec06a02583421fb83461f987de00280223929306774840686192a9029cb6e2ffa0062a38aba0028c16588803e7bb8eda08f82f28e38bde76b81f62709f72271845a83b409700992bd01ac026008857e4c7806a1f993b501ac0424ed87de0d1948a0b280960c1912e44d92025289bda0e18bfa3a79fda7679fce3ce8f422c18b0203380ca3f482aa3f1813a2049e0e1d98132398a0c1010d2961fb93b5009c026010806a2289dd20c68bee1b9800a00880a61fa87d602e962252a83862169206056929d02ecbee03e838621680ba056885a0889b2502ed15a0ec9189029c042009806a029802222894aa2169dd20c6800a02e82f6321929d02ec8a27748e76216800a)))) (q (q (q (ReplayFast.packedGroup 6 0x88096228809e044800a03e80da35d98e903ec07a02b80220d082ba0c68096228809e03280167a28202044800a07e89fa3738aa22dea04a2eca1d27bb8b4e25b82421dc8d8e5c4916a07640db01e80ae00883420328096228809e1bc8a8a05a8302044800a02588a20b940cb02588a208e4097008807a02b83420ae80167a28202044800a0748016025407b0058112002807a025a05502ae402008407b044802200288a20279dd20d080aa188839e1a18b2e3a28c3a3ac8a8a07e40170448016036807a03e802a03240fb00580da01e80ab044802200288a202aa045032e20a00580da01e8112008800a02e402b7629f1a008800a063806601d80ca1fd834200a407b01e8205005dd8a3008112008800a03ea05616380ae3c983422828d9a07c9f861dc801503ecc02044802200288a20279dd230c9ca209583422cb86227bb821e36640db0418a963008112008800a03e88a202a9ca28119f1a7629dd20d0811a008800a080833603d87720f180d903ec1063198c623008112008800a07381e2728834a03e41e302b83420088a967c69d8a04682fa08089da29e800a309812624683b5073c1062a58c667629f1a04480220028c1e1ce834a2298eaa309830e043834200a80c9041cc0204480220029e4630d8b222cb88a280c9eee2f681063bf8cea0978739044c022002811e7c68c0276283be0c783a210588a207388d23368cde49da2220d083ba0449e462cba0327bb8bd227f82da1cda2f60774113008811204789e61e1802a3af852a07898810e8c11e0088c020028c327288c362cb89e60e88cde3b788a609580690efccd6073c022018833e07343b725b83af00a80f50e9df1a900409b0269e710e8deb60cf8ea63b4439f80c80220958edd0a1c28690040db0368cc22dda33d04bc11e9008959012c8a22c88baa04b8c2a2258006586859201280aa53c4393228889a024405b008805a0d1438f1a19ed50e1dcb21709bc1085d90e639874e63c420700882161f98205064cc5a064859e16499290cec75a38a9c650cbda5a1609a410c9ccd68798e4679c83390b3c2ce28142e763a80210b3daa21708ba109ddae26cb85926a94267267826616885c66e8426772385926fe40570158275020ccde020820508ec23a30e425300880ee900409f3b78eda2cb809d00dc25200d859e0994097008809690042a77259d321649c090a8d99674c85c2702427763098be16498c5099c592648421b900812103cc0f23b340af0088b6e2ff830a1f980ad080c0221e5834e0c28341044c32e7f5403700d9945005c2020838016044421360d859260c40af02b80a507cc32600841c309d8021068c7ca07c4197046886a06582ce498419747d982d03dc6463af80f5032c19606880ca61541a316c85ba6164197623986216a989d032c5c6620406f01b80ca16d8ca101bc0ca6bd85c26a440130a887de086889a06580720b9851e0e182a601b80123398e466928212068883e07082661a78de9099c296099414f062800a053419706583870c78b8d099cb164814197099881a065426701c82e622682650bfc51a0bf4383050a40109fc81e09f437f2b88e75059c1660ddc376691874e69643771d2877d042c10a5589a110dcdc263879c1d0dbd61e574874a58d42d301c88160b443636e49a161d49b810d7d61e58b85ae55743570609eed079c1e6008435317b9ce21699969050c57e050419b15f8199013c57e013434f15f9e090d2c57e1c7433f15f9e4d0cec57e79d406315f80610cdc57e88940cf15f80cd02bc57e02b40a715f80a502ec57e02e40230088a11038c57e038410f15f810d0cbc57e62b412715f81250cac57e4ce409b15f80990c9c57e329431f15f83f50c5c57e8c0431315fa0290c3c57e30f430b15f8b850c1c57e0d2430315f8a150bfc57e11241ab15f81a90bec57e1c941a715f81a50bbc57e88542eb15fa1810b9c57e122415715f81550b6c57e15042d315f841d054c57e05442cb15f85690b1c57e73c42bb15fa4250abc57e7d842ab15f9f5d0a9c57e83f42a315f87a10a4c57e89e428f15f9e8d0a0c57e28a427f15f8d7909ec57e853427715f9eb109bc57e5f4426b15f9dc1097c57e5fe425715fa211093c57e594424b15f952d091c57e827424315f964d08dc57e87f423315f961508bc57e7a0422315f9ec9087c57e775421b15f9ded085c57e11f420f15f8471081c57e11d420315f846d07ec57e1c041f715f8dad070c57e15c414380a81ae14f8c06050419b049819a070813e20d41ef01281ee161858259d41ef5ce859259a41e71f983420d1857e2e18059078c6da46740db4519232036926d013cd3e76284a100ac04e00a41d30c680b307480b216d85ba076d98a6668ad263741d72818ba21679ade67c8ad26bb40b302c85ce5bf41d35bb866e16f9a6a7448ad274d414f4c782ca4a6401f007814d073c01e87d41c30079e4906fc01e07441bb0078975060c01e7dc410306d834103bc41600880ee8638dad) (ReplayFast.packedGroup 6 0x39d816d02dc0720108186876a22102cc01e01c803e2259eee05c8b2e3a181a20af8bb60e680b2010828a79ba1e625640b3007807200f889a2258c1e0e08e1502bc01e010812d028c32e68c408b047808a0d040977c1817101ec0727e08325007c022225801e4f6811e01e813e54989d227d89f2059827e5ff80a202580022bc4097007811e01e89d227d93da04f827e05980a27e08bde01c908a0628096226836d028c11e27489f65ff89f201c908a7cb80b2025c1820c4407b0078072062889a01e826a025853e0598e7604e8b3e0288215025c01e01c807a09a889a0d7801e0478c062ae807a02d93da35a800a27281560009f2e2cb81c901ec89a00780b601e87ee1f783420b480ba02b809502ec01e0478072004808a8d440b7207817102bc36e062409735a811e30197ea0258aba22693da062800a2728af22cc8b5e0fa931e4d8a1a24a6409701c801a00f835501ec07a00293b501ec17201e801d023c18a1109a9206284421b49206010814e67a407b205807208d8d6a062800a88c805e044808e01f401f05c807a007801205d407b007801201c9a4a39d881e04f8132226800201e89a29008b1e2398b2e152a032053407b01c8186301807a08f9eed01ec0420538549007c81601e801e052824a05d889a025825a1d740970628312042401f01e817601e881606280ae04f801e207881a01c807608881ae0c4804211782f63018aee22680960a789662f59db9025c52e045401f22680b601e862a206881e01e809635d8072006800a04f822206b94f2307801e0388ced02dc07a20580b306280af226810901ec02201c812602b80b2092807902cc02201c9d46061813a022827901ec89a225807200882fe02c81a601e40b302b8072008828e0d08afe301818502bc89a225807200882fe207881a0c581360d0807a025824a0a5829e14589662c980a5025c00a01f407b008800a178807a2c5824a01fdd8e53c407b0029201017ccd601e403700d801651a4037008886200d9dd202580367748e760028036017811e3008c362759f1a7748359017c00a00d80220488036774805602b834201f805d02bc036181407f002801603b9d8a7c6811a0eb405f0058251015c11e2798c0230d4037008807e0c28412101805e00580ee0029eea02c80ae047831e0cf807a76280b6275819202481b637e845e0bc803607f8a321ad8cae21a805619691bd02bc07e2db8bfe008830a002801603b88a202b40b301f841200580ee00882da036a40102bc0ba86ca055025c05e025802101fc05e008807e025c342083407f228801603b8022002807e02ea05600aa40101fc05e008800a047807e279807a024407f008800a01f833a0d0804d01fc02201ecd6a7ad405f008807a0c2805e0d08315017c01601e8cde00880ee01f8096900805d025c01601e8ce63378cd2008828e0c28c663189fca3749d4607a831901fc07a008830a01f83420cd407f008807a0c2831a0028ce6337828e22880b101ec07a0478cd649d9f1a02ba22101ec07a3338cca565807e1018412025815e032c31a00580e5025c0f201fc00a01e801603b80220868c0203a407b319801600880ee06ea402318807e0328dd20658412762810e0b69e6e338800a01e88a2071407b0088e2e37e8e122979cd601e9d3e6a09c0a62c8d2224b80961d586ee4dd41bb06580f300280f101fc1960028cee01f80f3228a05501fc01603b8022002807e90080ba76d89da0998e2a03c4197318801603b80221818cee065a40227b89da30d4197008800a203800a188a05600580220e38dfa38482a103addd2812890102bc00a335811e3318cda30092767c680ea2288c3600880ae2288cda33582f60b3831903ac11e7c6801603b800a1f79d8a00882f60c680ea1cf87c28cb93bd03ac27206580ea1b6916506ac24606e418f7aa882679c41532f68bc22f38bb62088151009c2f2009853d059c8160b1411305981120d884ce06341130dd84da12f81a9041c10604441c30b5831906ada3670a8752714418f7019a2a1d49bd5060c0420bd416b0109e6d04ec18a3998319029cc06029412714782a9044c7627fd410716b85821d898d1000c79a69281c2000802222688960048629000c1061e69e6e00082da00840031e6810601da35a79b9a4a0708e762b98aba7e88f860b0802208c81aa22688960c8817205781c2062800a2108e5e18c932a20789661d79db23a59f86000931e52283aa3d08fc61da87b60dc8e366b041071e68e762b99fa23e19a4a0df801a0d982de0b88172070811200888960414113002818601087ee0e282628cc410701087e21fb8312049824615884b21a940fb3588eb5036de6e1fd40cb7629fca29e9eea82240af27981f5027c38665740477639eee3578181003c00e01191f2034928101ec2a601e85a21719bad011c00e2f18045025c5c6025867e04e84de1319875025c5c6164843e03c84de61f407b16682a5005c022005807a02b834202588a202780ca3838286)) (q (ReplayFast.packedGroup 5 0x29800e00880ea087800a02080aa022805a02540ab008800a0ba831a0a080e1029c00e00880ea087a10202982ea0ae834e0c68ba203185ce3af9b79029c05a02280ea84080a6008809202f80ce27e892a1d740a703a800e008821e029805a1dc8035029c0da2828c020298089003c5e200880ea0cd87ea00880ea0ca8ce60cd8d7e1dc8096022800e02a9d8a04680f1016c77202340473aa8045010c0424c74003000805903dc0020ce40f300080f501bc00201b40eb00081e5039c00207b40e300081d5037c00206640db00081f1031c00228140bf000892502ec00281540b7000941902cc00289840af000a119029c0027e340a30008835027c00220c40970008829024c002229408f0008299022c00202f4087000827501ec00202489e61ce407758a8592587406b000806901cc1520634043000816100fc00288b800202785aa16d991d00ec00250681ee0bb4033000801602f400f00383a6008400f008a4020059d8a00340270008741007c002048401b1fa87e21cb401300080fd001c002001400b63a8003037889600080220048072006802601c889600080220048186007800a05ca0322cb80a604e402701c800200881863ed81720d0a0322cb80a5006c236022826d002c5ee0d4858a1554003226801e008889618c811e226800201c812a006800a0cc809600ca22227989f627491ea453819e05c400b047800a210801a00e89f227d80260c683b24d8402706280020028af22d78179006c896008889a000803e002929a1fb808e4ed400322680a2008808601c800a225811e02b803201d81ae27c801a26882f200987ee1f8836a000807a4ed814650c401b028811e00c89e6057889600682c2021803e0a781b2010800a210931e4d8929a0ea8f5280240af028811e22580220078e160ac8bda2f0807205a8141006c89a00680330078031006c02201c801a01d889a06f81a9028c01e05f4087021836600e815e031803e062800a21080ad00ec01e00e4087225801e008889a028889a008801e18c889a008801e38580720218e7630180c600f818a002884205789f285180af4a69fba4c740872258022021803e04e80b2053837a2bd80ad02cc896008801e06282b60478c0647a810614240a30478631021c89a0078022225878100fc02222580b20078072006818a002803e05c9eee2cb8e8602d811e011a1e64c78086070813a02840b701c803e7bb8e862cb892222580b2307801e062895a02d82da0c396c6) (ReplayFast.packedGroup 4 0x108021000c002228800e00280223058036001813e9008312268802a0568b2201c805e0774007005800210180361f98412228800a00880ba047804e02c8e2a00f89d682980520c640030019dd20c680361fa80160038022000805200896ce0b28209000c006774831a00d87ea00580020038022159809208ba12a0144007000800e008808a1588092093807d000c002003800a008806e00781fa0c1831e01787e60d187de00b872e02b4003002801a008800e00080065498011006c0361f9802207e8091004c1fa035400f00e808a0168022002800e047803200e80560b6831e0228026025801a01289e6021800601d89f227d80620bb80de480801201981fa084822601aa03276380460a486924ed822a03099ad01ad3b60349299015c00a01a802100ec032002800e008805601a4033002800e04780220c788a20e480e602d803a022803203e8406026403b008800a0e4800e22882da04789f6057807a0c780960068082028803a87783961fd80c9020c0b60398bda0ab80f5004c11e1f98101003c00a0048021002c0ea008821e00382ea00284120c68016101805348193224d980524a7400f022800e00287ea1dca1de027805b3aa94f1003c036023400b))) (ReplayFast.packedGroup 0 0x6000801603b40030008007)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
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
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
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
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1663:=zu 31 1 [29,27,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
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
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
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
  have Z1987:=zu 37 1 [33,45,5] (by decide)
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
  have Z2025:=zu 38 1 [39,36,54] (by decide)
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
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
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
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  intro h16 h56 h62 h64 h78 h92 h95 h96 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u63 := (R u64 (R u62 (R u56 (zu 63 0 [62,61,55] (by decide)) 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 (zu 63 0 [61,55,47] (by decide)) 56) 62) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s24557 := ⟨⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 33 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u96 Z811 96),(R (R (R (zp true [21,59,62] [] 0 0 (by decide)) u60 60) u63 63) u124 124),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1471,(zp false [53,57] [40] 1 0 (by decide)),Z1471,Z1471⟩,⟨bk109.2.1.2.2.2.2,(zp false [17,51,54] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z185,(R (R (zp true [25,59] [32] 0 1 (by decide)) u60 60) u124 124),Z185,Z185⟩,⟨(R u92 Z1023 92),(zp false [3,9] [40] 1 0 (by decide)),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1782,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z1782,Z1782⟩,⟨bk113.2.1.2.2.1,(R (zp false [29,30,51] [] 0 0 (by decide)) u95 95),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z349,(R (R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),Z349,Z349⟩,⟨Z1138,(zp false [9,51] [46] 0 1 (by decide)),Z1138,Z1138⟩,⟨Z1992,(R (R (zp false [9,15,30] [] 0 0 (by decide)) u16 16) u95 95),Z1992,Z1992⟩,(R u56 (zu 55 0 [54,51,23] (by decide)) 56)⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1250 u120 120),(zp false [20,24] [40] 1 0 (by decide)),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 42 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z894,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z894,Z894⟩,⟨Z1519,(R (R (zp false [3,15,30] [] 0 0 (by decide)) u16 16) u95 95),Z1519,Z1519⟩,⟨bk49.1.1.1.2.2.1,(zp false [18,29,57] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [7,11,26] [] 0 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1064,(zp false [3,51] [40] 1 0 (by decide)),Z1064,Z1064⟩,⟨Z1869,(zp false [5,20,29] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [51,53,57] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [11,19,62] [] 0 0 (by decide)) u63 63),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1154,(R (R (zp false [15,30] [40] 0 0 (by decide)) u16 16) u95 95),Z1154,Z1154⟩,⟨Z2046,(zp false [9,20,57] [] 0 0 (by decide)),Z2046,Z2046⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [14,26,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1313,(R (zp false [23,30] [46] 0 1 (by decide)) u95 95),Z1313,Z1313⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u95 95),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 7 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z941,(R (R (zp true [26,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z941,Z941⟩,⟨(R (R Z1570 u78 78) u126 126),(zp false [3,23,29] [] 0 0 (by decide)),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨bk113.1.1.2.1.1,(zp false [20,29,53] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z277,(zp true [7,14,26] [] 0 0 (by decide)),Z277,Z277⟩,⟨Z1096,(zp false [6,17] [40] 1 0 (by decide)),Z1096,Z1096⟩,⟨bk109.1.1.2.1.1,(zp false [5,29,54] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z394,(R (zp true [11,35,62] [] 0 0 (by decide)) u63 63),Z394,Z394⟩,⟨Z1177,(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),Z1177,Z1177⟩,⟨Z2080,(zp false [9,53,54] [] 0 0 (by decide)),Z2080,Z2080⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [19,26,62] [] 0 0 (by decide)) u63 63),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1342,(R (zp false [29,30] [46] 0 1 (by decide)) u95 95),Z1342,Z1342⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,18,24] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z139,(R (R (R (zp true [13,59] [16] 1 0 (by decide)) u60 60) u78 78) u124 124),Z139,Z139⟩,⟨Z992,(R (R (R (zp true [35,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),Z992,Z992⟩,⟨Z1754,(zp false [5,6,20] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.1.1.2.2,(zp false [23,29,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z320,(R (R (zp true [7,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z320,Z320⟩,⟨Z1112,(zp false [6,54] [40] 1 0 (by decide)),Z1112,Z1112⟩,⟨Z1972,(zp false [6,20,29] [] 0 0 (by decide)),Z1972,Z1972⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z459,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u63 63) u78 78),Z459,Z459⟩,⟨(R u56 Z1205 56),(zp false [18,29] [40] 1 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R u64 (R u62 (zu 61 0 [63,53,29] (by decide)) 62) 64)⟩,⟨⟨Z724,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u60 60) u124 124),Z724,Z724⟩,⟨(R u92 Z1388 92),(R (zp false [30,57] [40] 1 0 (by decide)) u95 95),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk109.2.1.1.1.2,(zp false [17,23,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 37 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u96 Z822 96),(R (zp true [22,26,62] [] 0 0 (by decide)) u63 63),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1491,(zp false [3,5,18] [] 0 0 (by decide)),Z1491,Z1491⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [18,20,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z190,(R (R (zp true [26,59] [32] 0 1 (by decide)) u60 60) u124 124),Z190,Z190⟩,⟨Z1027,(zp false [3,17] [46] 0 1 (by decide)),Z1027,Z1027⟩,⟨bk107.1.1.2.2.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.2.1,(zp false [29,33,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z353,(zp true [11,14,19] [] 0 0 (by decide)),Z353,Z353⟩,⟨Z1142,(zp false [9,57] [40] 1 0 (by decide)),Z1142,Z1142⟩,⟨Z1996,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z1996,Z1996⟩,(R u64 (R u56 (zu 55 0 [53,51,63] (by decide)) 56) 64)⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (zp true [13,38,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1276,(R (zp false [20,30] [46] 0 1 (by decide)) u95 95),Z1276,Z1276⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 44 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z908,(zp true [25,37,41] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1527,(zp false [3,17,18] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨bk49.1.1.2.2.2.2,(zp false [18,51,57] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [7,11,41] [] 0 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1071,(zp false [3,54] [40] 1 0 (by decide)),Z1071,Z1071⟩,⟨Z1880,(zp false [5,20,57] [] 0 0 (by decide)),Z1880,Z1880⟩,bk49.2.2.1.2.1⟩,⟨⟨Z381,(zp true [11,22,25] [] 0 0 (by decide)),Z381,Z381⟩,⟨Z1158,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1158,Z1158⟩,⟨Z2050,(zp false [9,23,51] [] 0 0 (by decide)),Z2050,Z2050⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z596,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z596,Z596⟩,⟨Z1317,(zp false [23,54] [46] 0 1 (by decide)),Z1317,Z1317⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [15,30,57] [] 0 0 (by decide)) u16 16) u95 95),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨Z88,(m.conC 6 (by decide)),Z88,Z88⟩,⟨Z967,(R (R (zp true [28,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z967,Z967⟩,⟨Z1589,(R (zp false [3,29,30] [] 0 0 (by decide)) u95 95),Z1589,Z1589⟩,⟨bk113.1.2.1.1.2.2,(zp false [20,51,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z289,(zp true [7,19,22] [] 0 0 (by decide)),Z289,Z289⟩,⟨Z1100,(zp false [6,20] [40] 1 0 (by decide)),Z1100,Z1100⟩,⟨Z1943,(zp false [5,51,53] [] 0 0 (by decide)),Z1943,Z1943⟩,(R u56 (zu 53 0 [55,37,21] (by decide)) 56)⟩,⟨⟨Z398,(R (R (zp true [11,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z398,Z398⟩,⟨Z1184,(zp false [17,51] [46] 0 1 (by decide)),Z1184,Z1184⟩,⟨Z2088,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z2088,Z2088⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [19,35,59] [] 0 0 (by decide)) u60 60) u124 124),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1347 92),(zp false [29,53] [40] 1 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk45.1.2.2.1.2.2,(zp false [17,18,57] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [14,26] [16] 1 0 (by decide)),Z158,Z158⟩,⟨Z999,(R (R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),Z999,Z999⟩,⟨Z1769,(zp false [5,9,20] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.1.2.2.1,(zp false [23,51,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z331,(zp true [7,28,35] [] 0 0 (by decide)),Z331,Z331⟩,⟨Z1122,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z1122,Z1122⟩,⟨Z1979,(zp false [6,29,33] [] 0 0 (by decide)),Z1979,Z1979⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩,⟨⟨Z475,(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z475,Z475⟩,⟨Z1213,(zp false [18,33] [40] 1 0 (by decide)),Z1213,Z1213⟩,⟨Z2175,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [21,28,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1412 u95 95),(zp false [33,53] [46] 0 1 (by decide)),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk109.1.2.1.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 38 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [22,35,59] [] 0 0 (by decide)) u60 60) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1509,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1509,Z1509⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [18,23,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z194,(R (R (zp true [37,59] [32] 0 1 (by decide)) u60 60) u124 124),Z194,Z194⟩,⟨Z1031,(zp false [3,20] [46] 0 1 (by decide)),Z1031,Z1031⟩,⟨Z1844,(zp false [5,17,51] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨Z2626,(zp false [29,39,57] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z359,(R (zp true [11,14,47] [] 0 0 (by decide)) u48 48),Z359,Z359⟩,⟨Z1146,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1146,Z1146⟩,⟨Z2020,(zp false [9,17,24] [] 0 0 (by decide)),Z2020,Z2020⟩,(R u64 (R u56 (zu 55 0 [53,63,23] (by decide)) 56) 64)⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u60 60) u63 63) u78 78) u124 124),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1286,(zp false [20,51] [46] 0 1 (by decide)),Z1286,Z1286⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zb 8 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 48 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z926,(R (R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),Z926,Z926⟩,⟨(R u62 Z1537 62),(zp false [3,17,53] [] 0 0 (by decide)),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨bk113.1.1.1.2.1,(zp false [20,23,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z261,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z261,Z261⟩,⟨Z1082,(zp false [5,18] [46] 0 1 (by decide)),Z1082,Z1082⟩,⟨Z1884,(zp false [5,23,51] [] 0 0 (by decide)),Z1884,Z1884⟩,bk113.2.2.1.1.2.2⟩,⟨⟨Z385,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z385,Z385⟩,⟨Z1162,(zp false [17,20] [40] 1 0 (by decide)),Z1162,Z1162⟩,⟨Z2056,(R (zp false [9,24,30] [] 0 0 (by decide)) u95 95),Z2056,Z2056⟩,(R u62 (zu 57 0 [61,49,25] (by decide)) 62)⟩,⟨⟨(R u92 Z603 92),(R (R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1327,(R (zp false [24,30] [46] 0 1 (by decide)) u95 95),Z1327,Z1327⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [7,59] [32] 0 1 (by decide)) u60 60) u124 124),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z981,(R (R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),Z981,Z981⟩,⟨(R u96 (R u92 Z1668 92) 96),(zp false [3,29,54] [] 0 0 (by decide)),(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,⟨Z2522,(zp false [23,24,53] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z296,(R (zp true [7,19,62] [] 0 0 (by decide)) u63 63),Z296,Z296⟩,⟨Z1104,(zp false [6,29] [40] 1 0 (by decide)),Z1104,Z1104⟩,⟨Z1959,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z1959,Z1959⟩,(R (R (zl 53 1 [52,55,49,61,37] (by decide)) u120 120) u126 126)⟩,⟨⟨Z405,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z405,Z405⟩,⟨Z1193,(zp false [17,54] [46] 0 1 (by decide)),Z1193,Z1193⟩,⟨(R Z2098 u120 120),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [19,37,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1351,(zp false [29,57] [40] 1 0 (by decide)),Z1351,Z1351⟩,⟨(R u45 Z2312 45),(zp false [17,20,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨Z162,(zp true [22,25] [16] 1 0 (by decide)),Z162,Z162⟩,⟨Z1008,(R (R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),Z1008,Z1008⟩,⟨Z1774,(zp false [5,9,57] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.2.1.1.1.1,(zp false [23,53,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z335,(zp true [7,35,37] [] 0 0 (by decide)),Z335,Z335⟩,⟨Z1127,(zp false [9,20] [40] 1 0 (by decide)),Z1127,Z1127⟩,⟨Z1984,(zp false [6,29,54] [] 0 0 (by decide)),Z1984,Z1984⟩,(R (zl 54 1 [55,50,62,38,22] (by decide)) u120 120)⟩,⟨⟨Z500,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u63 63) u78 78),Z500,Z500⟩,⟨(R Z1222 u32 32),(zp false [18,53] [40] 1 0 (by decide)),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2197,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Z2197,Z2197⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u95 95)⟩,⟨⟨Z761,(zp true [21,37,38] [] 0 0 (by decide)),Z761,Z761⟩,⟨(R u96 (R u92 Z1445 92) 96),(zp false [39,54] [46] 0 1 (by decide)),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨Z2329,(R (zp false [17,29,30] [] 0 0 (by decide)) u95 95),Z2329,Z2329⟩,(zb 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 41 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [22,38,62] [] 0 0 (by decide)) u63 63),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1515 u95 95),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R Z2484 u128 128),(zp false [18,29,39] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (R (R (zp true [47,59] [16] 1 0 (by decide)) u48 48) u60 60) u124 124),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1038,(zp false [3,29] [40] 1 0 (by decide)),Z1038,Z1038⟩,⟨Z1856,(zp false [5,18,23] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [29,53,54] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z366,(zp true [11,19,28] [] 0 0 (by decide)),Z366,Z366⟩,⟨Z1150,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1150,Z1150⟩,⟨Z2038,(zp false [9,17,57] [] 0 0 (by decide)),Z2038,Z2038⟩,(R u56 (zu 55 0 [51,39,23] (by decide)) 56)⟩,⟨⟨Z565,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u60 60) u124 124),Z565,Z565⟩,⟨Z1305,(zp false [20,57] [40] 1 0 (by decide)),Z1305,Z1305⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 8 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z931,(R (R (zp true [26,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z931,Z931⟩,⟨(R u96 Z1546 96),(zp false [3,18,51] [] 0 0 (by decide)),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨bk113.1.1.1.1.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z268,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z268,Z268⟩,⟨Z1091,(zp false [5,51] [46] 0 1 (by decide)),Z1091,Z1091⟩,⟨Z1888,(zp false [5,29,33] [] 0 0 (by decide)),Z1888,Z1888⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z390,(R (R (zp true [11,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z390,Z390⟩,⟨Z1166,(zp false [17,24] [40] 1 0 (by decide)),Z1166,Z1166⟩,⟨(R u56 Z2068 56),(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R (R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124) u126 126)⟩,⟨⟨Z609,(R (zp true [19,22,62] [] 0 0 (by decide)) u63 63),Z609,Z609⟩,⟨(R u92 Z1335 92),(zp false [24,53] [40] 1 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [11,47] [16] 1 0 (by decide)) u48 48),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z986,(R (R (zp true [35,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z986,Z986⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,53,54] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.1.2.2,(zp false [23,29,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z300,(zp true [7,22,38] [] 0 0 (by decide)),Z300,Z300⟩,⟨Z1108,(zp false [6,51] [40] 1 0 (by decide)),Z1108,Z1108⟩,⟨Z1966,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z1966,Z1966⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1199 u95 95),(zp false [18,20] [46] 0 1 (by decide)),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk109.2.2.1.2.1⟩,⟨⟨(R Z694 u16 16),(R (zp true [19,41,62] [] 0 0 (by decide)) u63 63),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1360,(R (zp false [30,53] [40] 1 0 (by decide)) u95 95),Z1360,Z1360⟩,⟨bk109.2.1.1.1.1,(zp false [17,20,57] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [25,26] [16] 1 0 (by decide)),Z176,Z176⟩,⟨Z1019,(R (R (R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u60 60) u63 63) u124 124),Z1019,Z1019⟩,⟨Z1778,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),Z1778,Z1778⟩,⟨Z2575,(zp false [24,29,53] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z344,(R (zp true [7,35,62] [] 0 0 (by decide)) u63 63),Z344,Z344⟩,⟨Z1131,(R (zp false [9,30] [40] 1 0 (by decide)) u95 95),Z1131,Z1131⟩,⟨Z1988,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z1988,Z1988⟩,(R u56 (zu 55 0 [54,53,39] (by decide)) 56)⟩,⟨⟨(R Z507 u78 78),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u96 Z1235 96),(zp false [18,57] [40] 1 0 (by decide)),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2203,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩,(m.conC 3 (by decide))⟩,⟨⟨(R Z775 u95 95),(R (zp true [21,37,62] [] 0 0 (by decide)) u63 63),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R (R u92 Z1463 92) u124 124),(zp false [51,57] [40] 1 0 (by decide)),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp false [17,29,54] [] 0 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 33 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u96 Z813 96),(zp true [22,25,41] [] 0 0 (by decide)),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1477,(zp false [53,57] [46] 0 1 (by decide)),Z1477,Z1477⟩,⟨bk109.2.1.2.2.1,(zp false [17,51,57] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z186,(zp true [26,41] [16] 1 0 (by decide)),Z186,Z186⟩,⟨(R u92 Z1024 92),(zp false [3,9] [46] 0 1 (by decide)),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [29,30,53] [] 0 0 (by decide)) u95 95),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z350,(R (R (R (zp true [7,59,62] [] 0 0 (by decide)) u60 60) u63 63) u124 124),Z350,Z350⟩,⟨Z1139,(zp false [9,53] [40] 1 0 (by decide)),Z1139,Z1139⟩,⟨Z1993,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z1993,Z1993⟩,(R u64 (R u56 (zu 55 0 [54,63,39] (by decide)) 56) 64)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1254,(zp false [20,29] [40] 1 0 (by decide)),Z1254,Z1254⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 42 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z904,(R (zp true [25,28,47] [] 0 0 (by decide)) u48 48),Z904,Z904⟩,⟨Z1524,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z1524,Z1524⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [18,30,57] [] 0 0 (by decide)) u95 95),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [7,11,28] [] 0 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1065,(zp false [3,51] [46] 0 1 (by decide)),Z1065,Z1065⟩,⟨Z1875,(zp false [5,20,51] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2681,(zp false [51,54,57] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z378 u16 16),(zp true [11,21,35] [] 0 0 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1155,(R (R (zp false [15,30] [40] 1 0 (by decide)) u16 16) u95 95),Z1155,Z1155⟩,⟨Z2047,(zp false [9,23,24] [] 0 0 (by decide)),Z2047,Z2047⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zp true [14,28,41] [] 0 0 (by decide)),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1314,(zp false [23,51] [46] 0 1 (by decide)),Z1314,Z1314⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u95 95),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 61 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z958,(R (R (zp true [26,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z958,Z958⟩,⟨Z1583,(R (zp false [3,23,30] [] 0 0 (by decide)) u95 95),Z1583,Z1583⟩,⟨bk113.1.2.1.1.1,(zp false [20,29,54] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z283,(zp true [7,14,28] [] 0 0 (by decide)),Z283,Z283⟩,⟨Z1097,(zp false [6,17] [46] 0 1 (by decide)),Z1097,Z1097⟩,⟨bk109.1.1.2.1.2,(zp false [5,29,57] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z395,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z395,Z395⟩,⟨Z1178,(zp false [17,33] [40] 1 0 (by decide)),Z1178,Z1178⟩,⟨Z2082,(zp false [9,53,57] [] 0 0 (by decide)),Z2082,Z2082⟩,bk107.2.2.2.1.1⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [19,28,35] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u92 Z1344 92),(zp false [29,33] [40] 1 0 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2294 u124 124),(zp false [17,18,29] [] 0 0 (by decide)),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (R (zp true [13,59] [32] 0 1 (by decide)) u60 60) u78 78) u124 124),Z141,Z141⟩,⟨Z993,(R (R (R (zp true [35,59,62] [] 0 0 (by decide)) u60 60) u63 63) u124 124),Z993,Z993⟩,⟨Z1755,(zp false [5,6,29] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.2.1.1,(R (zp false [23,30,54] [] 0 0 (by decide)) u95 95),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z328,(zp true [7,26,28] [] 0 0 (by decide)),Z328,Z328⟩,⟨Z1113,(zp false [6,54] [46] 0 1 (by decide)),Z1113,Z1113⟩,⟨Z1973,(zp false [6,23,29] [] 0 0 (by decide)),Z1973,Z1973⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z460,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z460,Z460⟩,⟨Z1207,(zp false [18,29] [46] 0 1 (by decide)),Z1207,Z1207⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R u62 (zu 61 0 [57,53,29] (by decide)) 62)⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [21,25,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1389 92),(R (zp false [30,57] [46] 0 1 (by decide)) u95 95),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 25 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 37 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u96 Z823 96),(R (R (zp true [22,28,59] [] 0 0 (by decide)) u60 60) u124 124),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z1497,(zp false [3,5,23] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [18,23,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z191,(R (R (zp true [28,59] [16] 1 0 (by decide)) u60 60) u124 124),Z191,Z191⟩,⟨Z1028,(zp false [3,18] [40] 1 0 (by decide)),Z1028,Z1028⟩,⟨bk107.1.1.2.2.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.2,(zp false [29,39,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z354,(zp true [11,14,22] [] 0 0 (by decide)),Z354,Z354⟩,⟨Z1143,(zp false [9,57] [46] 0 1 (by decide)),Z1143,Z1143⟩,⟨Z2006,(zp false [9,17,18] [] 0 0 (by decide)),Z2006,Z2006⟩,(R u56 (zu 55 0 [53,51,39] (by decide)) 56)⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u63 63) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1278,(zp false [20,33] [40] 1 0 (by decide)),Z1278,Z1278⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zb 7 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 44 5 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z920,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z920,Z920⟩,⟨(R u62 Z1528 62),(zp false [3,17,23] [] 0 0 (by decide)),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨bk49.1.1.2.2.2.1,(zp false [20,23,24] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [7,11,47] [] 0 0 (by decide)) u48 48),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1072,(zp false [3,57] [40] 1 0 (by decide)),Z1072,Z1072⟩,⟨Z1881,(zp false [5,23,29] [] 0 0 (by decide)),Z1881,Z1881⟩,bk49.2.1.2.2.2.1⟩,⟨⟨Z382,(zp true [11,22,26] [] 0 0 (by decide)),Z382,Z382⟩,⟨Z1159,(R (zp false [15,57] [46] 0 0 (by decide)) u16 16),Z1159,Z1159⟩,⟨(R u56 Z2052 56),(zp false [9,23,53] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R u92 Z597 92),(R (R (zp true [14,38,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1324,(zp false [23,57] [46] 0 1 (by decide)),Z1324,Z1324⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [7,14] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z969,(R (R (zp true [28,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z969,Z969⟩,⟨(R u96 (R u92 Z1662 92) 96),(zp false [3,29,39] [] 0 0 (by decide)),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨bk113.1.2.1.1.2.1,(zp false [20,53,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z292,(zp true [7,19,28] [] 0 0 (by decide)),Z292,Z292⟩,⟨Z1101,(zp false [6,20] [46] 0 1 (by decide)),Z1101,Z1101⟩,⟨Z1949,(zp false [5,53,54] [] 0 0 (by decide)),Z1949,Z1949⟩,(R u62 (zu 53 0 [61,37,21] (by decide)) 62)⟩,⟨⟨Z400,(R (R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),Z400,Z400⟩,⟨Z1186,(zp false [17,53] [40] 1 0 (by decide)),Z1186,Z1186⟩,⟨Z2090,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2090,Z2090⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [19,35,62] [] 0 0 (by decide)) u63 63),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u92 Z1348 92),(zp false [29,53] [46] 0 1 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk45.1.2.2.1.1,(zp false [17,20,23] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨Z159,(R (zp true [14,47] [16] 1 0 (by decide)) u48 48),Z159,Z159⟩,⟨Z1001,(R (R (R (zp true [37,59,62] [] 0 0 (by decide)) u60 60) u63 63) u124 124),Z1001,Z1001⟩,⟨Z1770,(zp false [5,9,23] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.1.2.2.2.2.1,(zp false [23,51,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z332,(zp true [7,28,37] [] 0 0 (by decide)),Z332,Z332⟩,⟨Z1124,(zp false [9,17] [40] 1 0 (by decide)),Z1124,Z1124⟩,⟨Z1981,(zp false [6,29,39] [] 0 0 (by decide)),Z1981,Z1981⟩,(R (zl 54 1 [55,52,50,62,22] (by decide)) u120 120)⟩,⟨⟨Z478,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u63 63) u78 78),Z478,Z478⟩,⟨(R u56 Z1214 56),(zp false [18,39] [40] 1 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2176,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,(R (R (zl 62 1 [63,60,58,46,30] (by decide)) u95 95) u128 128)⟩,⟨⟨Z750,(R (zp true [21,28,62] [] 0 0 (by decide)) u63 63),Z750,Z750⟩,⟨(R u96 (R u92 Z1440 92) 96),(zp false [33,54] [40] 1 0 (by decide)),(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨bk109.1.2.1.1.2,(zp false [17,24,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 38 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [22,37,47] [] 0 0 (by decide)) u48 48),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1510,(zp false [3,6,29] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨Z2479,(zp false [18,23,53] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [38,59] [32] 0 1 (by decide)) u60 60) u124 124),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u92 Z1032 92),(zp false [3,23] [46] 0 1 (by decide)),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1849,(zp false [5,17,53] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R u56 Z2647 56),(zp false [29,51,53] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z360,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u60 60) u124 124),Z360,Z360⟩,⟨Z1147,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1147,Z1147⟩,⟨Z2021,(zp false [9,17,29] [] 0 0 (by decide)),Z2021,Z2021⟩,(R u56 (zu 55 0 [53,39,23] (by decide)) 56)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [14,19,59] [] 0 0 (by decide)) u60 60) u124 124),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1301,(zp false [20,53] [40] 1 0 (by decide)),Z1301,Z1301⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u95 95),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 3 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z927,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z927,Z927⟩,⟨(R u62 Z1538 62),(zp false [3,17,54] [] 0 0 (by decide)),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z262,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z262,Z262⟩,⟨Z1083,(zp false [5,20] [40] 1 0 (by decide)),Z1083,Z1083⟩,⟨Z1885,(zp false [5,23,53] [] 0 0 (by decide)),Z1885,Z1885⟩,bk113.2.2.1.1.2.1⟩,⟨⟨Z386,(R (zp true [11,26,47] [] 0 0 (by decide)) u48 48),Z386,Z386⟩,⟨Z1163,(zp false [17,20] [46] 0 1 (by decide)),Z1163,Z1163⟩,⟨(R u56 Z2059 56),(zp false [9,24,57] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u62 (zu 57 0 [61,41,25] (by decide)) 62)⟩,⟨⟨(R u92 Z605 92),(R (R (R (zp true [14,59,62] [] 0 0 (by decide)) u60 60) u63 63) u124 124),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1328 u28 28),(zp false [24,33] [40] 1 0 (by decide)),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨bk43.2.1.2.1.1,(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [11,14] [16] 1 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z983,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z983,Z983⟩,⟨(R (R u96 (R Z1675 u95 95) 96) u128 128),(zp false [3,29,57] [] 0 0 (by decide)),(R (R u96 (R Z1675 u95 95) 96) u128 128),(R (R u96 (R Z1675 u95 95) 96) u128 128)⟩,⟨bk49.1.2.2.1.1,(zp false [23,24,57] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R Z297 u78 78),(zp true [7,21,37] [] 0 0 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1105,(zp false [6,29] [46] 0 1 (by decide)),Z1105,Z1105⟩,⟨Z1962,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z1962,Z1962⟩,(R (R (zl 53 1 [52,55,49,61,21] (by decide)) u120 120) u126 126)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1195 u95 95),(zp false [17,57] [40] 1 0 (by decide)),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R Z2099 u120 120),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z688,(R (zp true [19,38,62] [] 0 0 (by decide)) u63 63),Z688,Z688⟩,⟨Z1352,(zp false [29,57] [46] 0 1 (by decide)),Z1352,Z1352⟩,⟨bk109.1.2.2.2.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [22,26] [16] 1 0 (by decide)),Z164,Z164⟩,⟨Z1016,(R (R (R (zp true [38,59,62] [] 0 0 (by decide)) u60 60) u63 63) u124 124),Z1016,Z1016⟩,⟨Z1775,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1775,Z1775⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [24,29,30] [] 0 0 (by decide)) u95 95),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z336,(zp true [7,35,38] [] 0 0 (by decide)),Z336,Z336⟩,⟨Z1128,(zp false [9,23] [46] 0 1 (by decide)),Z1128,Z1128⟩,⟨Z1985,(zp false [6,51,53] [] 0 0 (by decide)),Z1985,Z1985⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z501,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z501,Z501⟩,⟨(R u96 Z1229 96),(zp false [18,53] [46] 0 1 (by decide)),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2200,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z2200,Z2200⟩,(zb 0 0 (by decide))⟩,⟨⟨Z772,(zp true [21,37,41] [] 0 0 (by decide)),Z772,Z772⟩,⟨(R u96 (R u92 Z1450 92) 96),(zp false [51,53] [40] 1 0 (by decide)),(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,⟨bk45.2.1.2.2.1,(zp false [17,29,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 29 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 41 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [22,41,59] [] 0 0 (by decide)) u60 60) u124 124),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1516 u95 95),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R Z2485 u128 128),(zp false [18,29,51] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (R (zp true [47,59] [32] 0 0 (by decide)) u48 48) u60 60) u124 124),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1042,(zp false [3,29] [46] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1858,(zp false [5,18,29] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R Z2677 u120 120),(zp false [29,53,57] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z369,(zp true [11,19,37] [] 0 0 (by decide)),Z369,Z369⟩,⟨Z1151,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z1151,Z1151⟩,⟨Z2041,(zp false [9,18,51] [] 0 0 (by decide)),Z2041,Z2041⟩,(R u64 (R u56 (zu 55 0 [63,39,23] (by decide)) 56) 64)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (zp true [14,22,59] [] 0 0 (by decide)) u60 60) u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1306,(zp false [23,24] [46] 0 1 (by decide)),Z1306,Z1306⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z932,(R (zp true [26,37,47] [] 0 0 (by decide)) u48 48),Z932,Z932⟩,⟨(R u96 Z1547 96),(zp false [3,18,53] [] 0 0 (by decide)),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [20,29,30] [] 0 0 (by decide)) u95 95),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z270,(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z270,Z270⟩,⟨Z1093,(zp false [5,53] [46] 0 1 (by decide)),Z1093,Z1093⟩,⟨Z1889,(zp false [5,29,39] [] 0 0 (by decide)),Z1889,Z1889⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z391,(zp true [11,35,38] [] 0 0 (by decide)),Z391,Z391⟩,⟨Z1168,(zp false [17,29] [40] 1 0 (by decide)),Z1168,Z1168⟩,⟨Z2076,(zp false [9,33,57] [] 0 0 (by decide)),Z2076,Z2076⟩,(R (R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124) u126 126)⟩,⟨⟨(R u92 Z610 92),(zp true [19,25,35] [] 0 0 (by decide)),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 Z1336 92),(zp false [24,54] [40] 1 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zp true [11,59] [32] 0 1 (by decide)) u60 60) u124 124),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z988,(R (R (zp true [35,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z988,Z988⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,53,57] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.2.1,(zp false [23,29,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z308,(R (zp true [7,22,47] [] 0 0 (by decide)) u48 48),Z308,Z308⟩,⟨Z1109,(zp false [6,51] [46] 0 1 (by decide)),Z1109,Z1109⟩,⟨Z1967,(zp false [6,17,29] [] 0 0 (by decide)),Z1967,Z1967⟩,(R (R (zl 53 1 [55,49,61,37,21] (by decide)) u120 120) u126 126)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1200 u95 95),(zp false [18,23] [46] 0 1 (by decide)),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨(R Z695 u16 16),(R (R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1371,(R (zp false [30,53] [46] 0 1 (by decide)) u95 95),Z1371,Z1371⟩,⟨bk109.1.2.2.1.2,(zp false [17,23,24] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z178,(zp true [25,41] [16] 1 0 (by decide)),Z178,Z178⟩,⟨(R u92 Z1020 92),(zp false [3,5] [46] 0 1 (by decide)),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1779,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z1779,Z1779⟩,⟨bk49.2.1.1.2.2.2,(zp false [24,29,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z346,(zp true [7,37,38] [] 0 0 (by decide)),Z346,Z346⟩,⟨Z1133,(R (zp false [9,30] [46] 0 1 (by decide)) u95 95),Z1133,Z1133⟩,⟨Z1989,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z1989,Z1989⟩,(R u56 (zu 55 0 [54,53,23] (by decide)) 56)⟩,⟨⟨(R Z508 u78 78),(R (R (R (zp true [13,26,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u96 Z1238 96),(zp false [18,57] [46] 0 1 (by decide)),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2204,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩,(zb 0 4 (by decide))⟩,⟨⟨(R Z776 u95 95),(R (R (zp true [21,38,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1466,(zp false [51,57] [46] 0 1 (by decide)),Z1466,Z1466⟩,⟨bk45.2.1.2.1.1,(zp false [17,29,57] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 35 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z820 96),(R (R (zp true [22,25,59] [] 0 0 (by decide)) u60 60) u124 124),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1489,(zp false [54,57] [40] 1 0 (by decide)),Z1489,Z1489⟩,⟨(R (R Z2381 u78 78) u126 126),(zp false [17,53,54] [] 0 0 (by decide)),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z188,(R (zp true [26,47] [16] 1 0 (by decide)) u48 48),Z188,Z188⟩,⟨Z1025,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z1025,Z1025⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.1,(R (zp false [29,30,54] [] 0 0 (by decide)) u95 95),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z351,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78),Z351,Z351⟩,⟨Z1140,(zp false [9,53] [46] 0 1 (by decide)),Z1140,Z1140⟩,⟨Z1994,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z1994,Z1994⟩,(R u64 (R u56 (zu 55 0 [54,63,23] (by decide)) 56) 64)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [13,35,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1255,(zp false [20,29] [46] 0 1 (by decide)),Z1255,Z1255⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zb 5 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 44 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z905,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z905,Z905⟩,⟨Z1525,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z1525,Z1525⟩,⟨bk49.1.1.2.1.2.1,(zp false [18,51,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [7,11,35] [] 0 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1067,(zp false [3,53] [40] 1 0 (by decide)),Z1067,Z1067⟩,⟨Z1876,(zp false [5,20,53] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.2.1.1.2.2,(zp false [53,54,57] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z379 u16 16),(zp true [11,21,37] [] 0 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1156,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),Z1156,Z1156⟩,⟨Z2048,(zp false [9,23,29] [] 0 0 (by decide)),Z2048,Z2048⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (zp true [14,28,59] [] 0 0 (by decide)) u60 60) u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1315,(zp false [23,53] [40] 1 0 (by decide)),Z1315,Z1315⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u95 95),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 61 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z959,(R (R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),Z959,Z959⟩,⟨Z1584,(zp false [3,23,51] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z285,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u60 60) u124 124),Z285,Z285⟩,⟨Z1098,(zp false [6,18] [40] 1 0 (by decide)),Z1098,Z1098⟩,⟨bk109.1.1.2.2.2.1,(zp false [5,33,53] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R u62 (R u56 (zu 53 0 [55,61,37] (by decide)) 56) 62)⟩,⟨⟨Z396,(R (R (zp true [11,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z396,Z396⟩,⟨Z1180,(zp false [17,39] [40] 1 0 (by decide)),Z1180,Z1180⟩,⟨Z2084,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2084,Z2084⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [19,28,59] [] 0 0 (by decide)) u60 60) u124 124),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1345 92),(zp false [29,51] [40] 1 0 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk45.1.2.2.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨Z146,(zp true [14,22] [16] 1 0 (by decide)),Z146,Z146⟩,⟨Z995,(R (R (zp true [37,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z995,Z995⟩,⟨Z1756,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z1756,Z1756⟩,⟨bk113.1.2.2.1.2.1,(zp false [23,33,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z329,(R (R (zp true [7,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z329,Z329⟩,⟨Z1114,(zp false [6,57] [40] 1 0 (by decide)),Z1114,Z1114⟩,⟨Z1975,(R (zp false [6,23,30] [] 0 0 (by decide)) u95 95),Z1975,Z1975⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z471,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z471,Z471⟩,⟨(R u56 Z1208 56),(R (zp false [18,30] [40] 1 0 (by decide)) u95 95),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2155,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,(R u62 (zl 61 0 [60,57,53,45,29] (by decide)) 62)⟩,⟨⟨(R Z747 u16 16),(zp true [21,26,28] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1390 92),(zp false [33,51] [40] 1 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk109.1.2.2.1.1,(zp false [17,23,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 37 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z825 u78 78),(R (zp true [22,28,62] [] 0 0 (by decide)) u63 63),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1500,(zp false [3,5,29] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [18,23,30] [] 0 0 (by decide)) u95 95),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z192,(R (R (zp true [28,59] [32] 0 1 (by decide)) u60 60) u124 124),Z192,Z192⟩,⟨(R u92 Z1029 92),(zp false [3,18] [46] 0 1 (by decide)),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1833,(zp false [5,17,29] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.1.2.2.2,(zp false [29,39,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z356,(zp true [11,14,25] [] 0 0 (by decide)),Z356,Z356⟩,⟨Z1144,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1144,Z1144⟩,⟨Z2017,(zp false [9,17,20] [] 0 0 (by decide)),Z2017,Z2017⟩,(R u56 (zu 55 0 [53,51,23] (by decide)) 56)⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (R (zp true [13,41,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1279,(zp false [20,39] [40] 1 0 (by decide)),Z1279,Z1279⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u95 95),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z922,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z922,Z922⟩,⟨(R u62 Z1529 62),(zp false [3,17,29] [] 0 0 (by decide)),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨bk49.1.2.1.1.2.1,(zp false [20,23,29] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z244,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u60 60) u124 124),Z244,Z244⟩,⟨Z1076,(zp false [3,57] [46] 0 1 (by decide)),Z1076,Z1076⟩,⟨Z1882,(zp false [5,23,33] [] 0 0 (by decide)),Z1882,Z1882⟩,bk49.2.1.2.2.1⟩,⟨⟨Z383,(R (zp true [11,22,47] [] 0 0 (by decide)) u48 48),Z383,Z383⟩,⟨Z1160,(zp false [17,18] [40] 1 0 (by decide)),Z1160,Z1160⟩,⟨Z2053,(zp false [9,23,57] [] 0 0 (by decide)),Z2053,Z2053⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u92 Z599 92),(R (R (zp true [14,41,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1325,(zp false [24,29] [40] 1 0 (by decide)),Z1325,Z1325⟩,⟨(R u107 Z2241 107),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [7,26] [16] 1 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z979,(R (R (zp true [28,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z979,Z979⟩,⟨(R u96 (R u92 Z1663 92) 96),(zp false [3,29,51] [] 0 0 (by decide)),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨bk113.1.1.1.1.1,(zp false [20,53,57] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R Z294 u78 78),(zp true [7,19,41] [] 0 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1102,(zp false [6,23] [46] 0 1 (by decide)),Z1102,Z1102⟩,⟨Z1955,(zp false [5,53,57] [] 0 0 (by decide)),Z1955,Z1955⟩,(zu 53 1 [52,37,21] (by decide))⟩,⟨⟨Z402,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z402,Z402⟩,⟨Z1187,(zp false [17,53] [46] 0 1 (by decide)),Z1187,Z1187⟩,⟨Z2093,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z2093,Z2093⟩,(m.sepC 60 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [19,37,41] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u92 Z1349 92),(zp false [29,54] [40] 1 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨Z160,(R (R (zp true [14,59] [32] 0 1 (by decide)) u60 60) u124 124),Z160,Z160⟩,⟨Z1002,(R (R (zp true [38,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1002,Z1002⟩,⟨Z1771,(zp false [5,9,29] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.2.2.1,(zp false [23,51,57] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z333,(R (R (zp true [7,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z333,Z333⟩,⟨Z1125,(zp false [9,18] [40] 1 0 (by decide)),Z1125,Z1125⟩,⟨Z1982,(zp false [6,29,51] [] 0 0 (by decide)),Z1982,Z1982⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120)⟩,⟨⟨Z485,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z485,Z485⟩,⟨(R u56 Z1217 56),(zp false [18,51] [40] 1 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2177,(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u95 95),Z2177,Z2177⟩,(R (R (zl 62 1 [63,60,54,46,30] (by decide)) u95 95) u128 128)⟩,⟨⟨Z752,(zp true [21,35,37] [] 0 0 (by decide)),Z752,Z752⟩,⟨(R u92 Z1441 92),(zp false [33,57] [40] 1 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk109.2.1.2.1.1,(zp false [17,24,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 28 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 38 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [22,37,62] [] 0 0 (by decide)) u63 63),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1513 u95 95),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R Z2482 u128 128),(zp false [18,24,51] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [41,59] [32] 0 1 (by decide)) u60 60) u124 124),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1034,(zp false [3,24] [40] 1 0 (by decide)),Z1034,Z1034⟩,⟨Z1850,(zp false [5,17,54] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2670,(zp false [29,51,54] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z363,(zp true [11,19,22] [] 0 0 (by decide)),Z363,Z363⟩,⟨Z1148,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1148,Z1148⟩,⟨Z2025,(zp false [9,17,51] [] 0 0 (by decide)),Z2025,Z2025⟩,(R u64 (R u56 (zu 55 0 [51,63,39] (by decide)) 56) 64)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [14,19,62] [] 0 0 (by decide)) u63 63),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1302,(zp false [20,54] [40] 1 0 (by decide)),Z1302,Z1302⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 9 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z928,(R (R (R (zp true [25,59,62] [] 0 0 (by decide)) u60 60) u63 63) u124 124),Z928,Z928⟩,⟨(R u62 Z1539 62),(zp false [3,18,23] [] 0 0 (by decide)),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,23,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z263,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z263,Z263⟩,⟨Z1089,(zp false [5,23] [46] 0 1 (by decide)),Z1089,Z1089⟩,⟨Z1886,(zp false [5,23,57] [] 0 0 (by decide)),Z1886,Z1886⟩,bk113.2.2.1.1.1⟩,⟨⟨Z388,(R (R (zp true [11,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z388,Z388⟩,⟨Z1164,(zp false [17,23] [40] 1 0 (by decide)),Z1164,Z1164⟩,⟨(R u56 Z2061 56),(zp false [9,29,53] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R u92 Z607 92),(R (R (zp true [19,21,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1330 u28 28),(zp false [24,39] [40] 1 0 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [11,25] [16] 1 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z984,(R (R (R (zp true [28,59,62] [] 0 0 (by decide)) u60 60) u63 63) u124 124),Z984,Z984⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,51,53] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.1,(R (zp false [23,29,30] [] 0 0 (by decide)) u95 95),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R Z298 u78 78),(R (R (zp true [7,21,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1106,(R (zp false [6,30] [40] 1 0 (by decide)) u95 95),Z1106,Z1106⟩,⟨Z1964,(R (R (zp false [6,15,30] [] 0 0 (by decide)) u16 16) u95 95),Z1964,Z1964⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u120 120)⟩,⟨⟨Z429,(R (R (R (zp true [13,14,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z429,Z429⟩,⟨(R Z1196 u95 95),(zp false [17,57] [46] 0 1 (by decide)),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R Z2100 u120 120),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,bk109.2.2.2.2.1⟩,⟨⟨(R Z692 u16 16),(R (zp true [19,41,47] [] 0 0 (by decide)) u48 48),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1353,(R (zp false [30,51] [40] 1 0 (by decide)) u95 95),Z1353,Z1353⟩,⟨bk109.1.2.2.2.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨Z165,(R (zp true [22,47] [16] 1 0 (by decide)) u48 48),Z165,Z165⟩,⟨(R u92 Z1017 92),(R (R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1776,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1776,Z1776⟩,⟨bk113.1.2.1.2.1,(zp false [24,29,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z340,(zp true [7,35,41] [] 0 0 (by decide)),Z340,Z340⟩,⟨Z1129,(zp false [9,24] [40] 1 0 (by decide)),Z1129,Z1129⟩,⟨Z1986,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z1986,Z1986⟩,(R u56 (zu 55 0 [54,53,51] (by decide)) 56)⟩,⟨⟨Z505,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78),Z505,Z505⟩,⟨Z1230,(zp false [18,54] [40] 1 0 (by decide)),Z1230,Z1230⟩,⟨Z2201,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z2201,Z2201⟩,(zb 0 2 (by decide))⟩,⟨⟨(R Z773 u95 95),(R (zp true [21,37,47] [] 0 0 (by decide)) u48 48),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u96 (R u92 Z1451 92) 96),(zp false [51,53] [46] 0 1 (by decide)),(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [17,29,51] [] 0 0 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,(zb 29 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 41 3 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1517,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1517,Z1517⟩,⟨(R Z2486 u128 128),(zp false [18,29,53] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u60 60) u124 124),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1044,(R (zp false [3,30] [40] 1 0 (by decide)) u95 95),Z1044,Z1044⟩,⟨Z1859,(zp false [5,18,51] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R Z2678 u124 124),(zp false [33,39,53] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z372,(zp true [11,19,41] [] 0 0 (by decide)),Z372,Z372⟩,⟨Z1152,(R (zp false [15,29] [40] 0 0 (by decide)) u16 16),Z1152,Z1152⟩,⟨Z2043,(zp false [9,20,23] [] 0 0 (by decide)),Z2043,Z2043⟩,(m.sepC 56 (by decide))⟩,⟨⟨(R Z587 u16 16),(R (zp true [14,22,62] [] 0 0 (by decide)) u63 63),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1307,(zp false [23,29] [40] 1 0 (by decide)),Z1307,Z1307⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z933,(R (R (zp true [26,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z933,Z933⟩,⟨Z1550,(zp false [3,18,54] [] 0 0 (by decide)),Z1550,Z1550⟩,⟨bk113.1.1.2.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z272,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u63 63) u78 78),Z272,Z272⟩,⟨Z1094,(zp false [5,57] [46] 0 1 (by decide)),Z1094,Z1094⟩,⟨Z1890,(zp false [5,29,51] [] 0 0 (by decide)),Z1890,Z1890⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z392,(zp true [11,35,41] [] 0 0 (by decide)),Z392,Z392⟩,⟨Z1172,(zp false [17,29] [46] 0 1 (by decide)),Z1172,Z1172⟩,⟨Z2077,(zp false [9,39,57] [] 0 0 (by decide)),Z2077,Z2077⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [19,25,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1337 92),(zp false [24,57] [40] 1 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z989,(R (R (zp true [35,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z989,Z989⟩,⟨Z1731,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z1731,Z1731⟩,⟨bk49.1.2.2.2.2.2,(zp false [23,29,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z309,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u60 60) u124 124),Z309,Z309⟩,⟨Z1110,(zp false [6,53] [40] 1 0 (by decide)),Z1110,Z1110⟩,⟨Z1968,(zp false [6,18,29] [] 0 0 (by decide)),Z1968,Z1968⟩,(m.sepC 54 (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1201,(zp false [18,24] [40] 1 0 (by decide)),Z1201,Z1201⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R u64 (R u62 (zu 61 0 [63,57,53] (by decide)) 62) 64)⟩,⟨⟨Z696,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z696,Z696⟩,⟨(R Z1383 u28 28),(R (zp false [30,54] [40] 1 0 (by decide)) u95 95),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk109.2.1.1.2.1,(zp false [17,23,29] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨Z180,(R (zp true [25,47] [16] 1 0 (by decide)) u48 48),Z180,Z180⟩,⟨Z1021,(zp false [3,6] [40] 1 0 (by decide)),Z1021,Z1021⟩,⟨Z1780,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u95 95),Z1780,Z1780⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z347,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z347,Z347⟩,⟨Z1134,(zp false [9,33] [40] 1 0 (by decide)),Z1134,Z1134⟩,⟨Z1990,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z1990,Z1990⟩,(R u64 (R u56 (zu 55 0 [54,51,63] (by decide)) 56) 64)⟩,⟨⟨(R Z510 u78 78),(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u96 Z1241 96),(zp false [20,23] [40] 1 0 (by decide)),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2205,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u95 95),Z2205,Z2205⟩,(m.conC 4 (by decide))⟩,⟨⟨Z808,(R (R (zp true [21,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z808,Z808⟩,⟨Z1467,(zp false [53,54] [40] 1 0 (by decide)),Z1467,Z1467⟩,⟨(R u62 bk45.2.2.1.2.1 62),(zp false [17,39,53] [] 0 0 (by decide)),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,(zb 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 35 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z821,(R (R (zp true [22,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z821,Z821⟩,⟨Z1490,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1490,Z1490⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,53,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z189,(R (R (zp true [26,59] [16] 1 0 (by decide)) u60 60) u124 124),Z189,Z189⟩,⟨(R u92 Z1026 92),(zp false [3,17] [40] 1 0 (by decide)),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.2.2.1,(zp false [29,33,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z352,(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z352,Z352⟩,⟨Z1141,(zp false [9,54] [40] 1 0 (by decide)),Z1141,Z1141⟩,⟨Z1995,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z1995,Z1995⟩,(R u56 (zu 55 0 [54,39,23] (by decide)) 56)⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1275,(R (zp false [20,30] [40] 1 0 (by decide)) u95 95),Z1275,Z1275⟩,⟨bk43.2.1.1.1.1,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 44 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z906,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z906,Z906⟩,⟨(R u62 Z1526 62),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨bk49.1.1.2.1.2.2,(zp false [18,51,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [7,11,38] [] 0 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1070,(zp false [3,53] [46] 0 1 (by decide)),Z1070,Z1070⟩,⟨Z1879,(zp false [5,20,54] [] 0 0 (by decide)),Z1879,Z1879⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z380,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u60 60) u124 124),Z380,Z380⟩,⟨Z1157,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),Z1157,Z1157⟩,⟨Z2049,(zp false [9,23,39] [] 0 0 (by decide)),Z2049,Z2049⟩,bk113.2.2.2.2.2.1⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [14,35,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1316,(zp false [23,53] [46] 0 1 (by decide)),Z1316,Z1316⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u95 95),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 61 5 (by decide)),Z87,Z87⟩,⟨Z962,(R (R (R (zp true [26,59,62] [] 0 0 (by decide)) u60 60) u63 63) u124 124),Z962,Z962⟩,⟨Z1586,(zp false [3,23,53] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.2.2.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z286,(R (zp true [7,14,62] [] 0 0 (by decide)) u63 63),Z286,Z286⟩,⟨Z1099,(zp false [6,18] [46] 0 1 (by decide)),Z1099,Z1099⟩,⟨Z1939,(zp false [5,39,53] [] 0 0 (by decide)),Z1939,Z1939⟩,(R u62 (R u56 (zu 53 0 [55,61,21] (by decide)) 56) 62)⟩,⟨⟨Z397,(R (zp true [11,41,47] [] 0 0 (by decide)) u48 48),Z397,Z397⟩,⟨Z1181,(zp false [17,51] [40] 1 0 (by decide)),Z1181,Z1181⟩,⟨Z2086,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2086,Z2086⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.2.1,(zp true [19,35,41] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1346 92),(zp false [29,51] [46] 0 1 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk45.2.1.1.1.1,(zp false [17,18,54] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨Z152,(zp true [14,25] [16] 1 0 (by decide)),Z152,Z152⟩,⟨Z996,(R (R (zp true [37,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z996,Z996⟩,⟨Z1768,(zp false [5,9,17] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.1.2.2.2,(zp false [23,33,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z330,(R (zp true [7,26,62] [] 0 0 (by decide)) u63 63),Z330,Z330⟩,⟨Z1115,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1115,Z1115⟩,⟨Z1976,(R (zp false [6,29,30] [] 0 0 (by decide)) u95 95),Z1976,Z1976⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z472,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z472,Z472⟩,⟨(R u56 Z1211 56),(R (zp false [18,30] [46] 0 1 (by decide)) u95 95),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2173,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z2173,Z2173⟩,(zu 62 1 [60,58,54] (by decide))⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [21,26,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 Z1395 92),(zp false [33,53] [40] 1 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,23,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 26 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 38 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [22,35,37] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1501,(zp false [3,5,51] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [18,23,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z193,(R (R (zp true [35,59] [32] 0 1 (by decide)) u60 60) u124 124),Z193,Z193⟩,⟨(R u92 Z1030 92),(zp false [3,20] [40] 1 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1837,(zp false [5,17,39] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.1.1.2.1,(zp false [29,39,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z357,(zp true [11,14,41] [] 0 0 (by decide)),Z357,Z357⟩,⟨Z1145,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1145,Z1145⟩,⟨Z2018,(zp false [9,17,23] [] 0 0 (by decide)),Z2018,Z2018⟩,(R u64 (R u56 (zu 55 0 [53,63,39] (by decide)) 56) 64)⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u60 60) u78 78) u124 124),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1281,(zp false [20,51] [40] 1 0 (by decide)),Z1281,Z1281⟩,⟨(R u43 Z2225 43),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 10 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z923,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z923,Z923⟩,⟨Z1536,(zp false [3,17,51] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨(R u49 Z2505 49),(R (zp false [20,23,30] [] 0 0 (by decide)) u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,(R (zp true [7,11,62] [] 0 0 (by decide)) u63 63),Z247,Z247⟩,⟨Z1077,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1077,Z1077⟩,⟨Z1883,(zp false [5,23,39] [] 0 0 (by decide)),Z1883,Z1883⟩,bk113.2.2.1.2.1⟩,⟨⟨Z384,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u60 60) u124 124),Z384,Z384⟩,⟨Z1161,(zp false [17,18] [46] 0 1 (by decide)),Z1161,Z1161⟩,⟨(R u56 Z2055 56),(zp false [9,24,29] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z602,(R (zp true [14,41,62] [] 0 0 (by decide)) u63 63),Z602,Z602⟩,⟨Z1326,(R (zp false [24,30] [40] 1 0 (by decide)) u95 95),Z1326,Z1326⟩,⟨Z2242,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z2242,Z2242⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [7,26] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z980,(R (R (zp true [28,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z980,Z980⟩,⟨(R u96 Z1665 96),(zp false [3,29,53] [] 0 0 (by decide)),(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R u113 Z2521 113),(zp false [23,24,39] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [7,19,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1103,(zp false [6,24] [40] 1 0 (by decide)),Z1103,Z1103⟩,⟨Z1956,(zp false [6,9,29] [] 0 0 (by decide)),Z1956,Z1956⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨Z404,(R (R (R (zp true [11,59,62] [] 0 0 (by decide)) u60 60) u63 63) u124 124),Z404,Z404⟩,⟨Z1190,(zp false [17,54] [40] 1 0 (by decide)),Z1190,Z1190⟩,⟨(R Z2096 u120 120),(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u95 95),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u62 bk45.2.2.2.1.1 62)⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [19,37,47] [] 0 0 (by decide)) u48 48),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1350,(zp false [29,54] [46] 0 1 (by decide)),Z1350,Z1350⟩,⟨bk45.1.2.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [21,37] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1005,(R (zp true [38,41,62] [] 0 0 (by decide)) u63 63),Z1005,Z1005⟩,⟨Z1772,(zp false [5,9,53] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.2.1.2.2,(zp false [23,53,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z334,(R (zp true [7,28,62] [] 0 0 (by decide)) u63 63),Z334,Z334⟩,⟨Z1126,(zp false [9,18] [46] 0 1 (by decide)),Z1126,Z1126⟩,⟨Z1983,(zp false [6,29,53] [] 0 0 (by decide)),Z1983,Z1983⟩,(R (zl 54 1 [55,52,62,38,22] (by decide)) u120 120)⟩,⟨⟨Z489,(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z489,Z489⟩,⟨(R u56 Z1220 56),(zp false [18,51] [46] 0 1 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2178,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩,(R (R (zl 62 1 [63,58,54,46,30] (by decide)) u95 95) u128 128)⟩,⟨⟨Z755,(R (R (zp true [21,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z755,Z755⟩,⟨(R u96 (R u92 Z1444 92) 96),(zp false [33,57] [46] 0 1 (by decide)),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨(R u109 Z2328 109),(zp false [17,24,57] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 41 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [22,38,59] [] 0 0 (by decide)) u60 60) u124 124),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1514 u95 95),(zp false [3,9,29] [] 0 0 (by decide)),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨Z2483,(R (zp false [18,29,30] [] 0 0 (by decide)) u95 95),Z2483,Z2483⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (R (zp true [47,59] [16] 0 0 (by decide)) u48 48) u60 60) u124 124),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u92 Z1035 92),(zp false [3,24] [46] 0 1 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1853,(zp false [5,17,57] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [29,51,57] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z365,(zp true [11,19,26] [] 0 0 (by decide)),Z365,Z365⟩,⟨Z1149,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1149,Z1149⟩,⟨Z2032,(zp false [9,17,53] [] 0 0 (by decide)),Z2032,Z2032⟩,(R u64 (R u56 (zu 55 0 [51,63,23] (by decide)) 56) 64)⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [14,21,37] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1304,(zp false [20,54] [46] 0 1 (by decide)),Z1304,Z1304⟩,⟨bk107.2.1.1.1.1,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z930,(R (R (zp true [26,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z930,Z930⟩,⟨(R Z1540 u32 32),(zp false [3,18,29] [] 0 0 (by decide)),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,23,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z267,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z267,Z267⟩,⟨Z1090,(zp false [5,29] [40] 1 0 (by decide)),Z1090,Z1090⟩,⟨Z1887,(R (zp false [5,29,30] [] 0 0 (by decide)) u95 95),Z1887,Z1887⟩,bk113.2.2.2.1.1⟩,⟨⟨Z389,(zp true [11,28,35] [] 0 0 (by decide)),Z389,Z389⟩,⟨Z1165,(zp false [17,23] [46] 0 1 (by decide)),Z1165,Z1165⟩,⟨(R u56 Z2065 56),(zp false [9,29,57] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R (R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124) u126 126)⟩,⟨⟨(R u92 Z608 92),(R (R (zp true [19,22,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 Z1334 92),(zp false [24,51] [40] 1 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [11,26] [16] 1 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z985,(zp true [35,37,38] [] 0 0 (by decide)),Z985,Z985⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,51,54] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.2.1,(zp false [23,29,33] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z299 u78 78),(zp true [7,22,28] [] 0 0 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1107,(R (zp false [6,30] [46] 0 1 (by decide)) u95 95),Z1107,Z1107⟩,⟨Z1965,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Z1965,Z1965⟩,(R (R (zl 53 1 [52,55,61,37,21] (by decide)) u120 120) u126 126)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1198 u95 95),(zp false [18,20] [40] 1 0 (by decide)),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R Z2101 u120 120),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [19,41,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1358,(R (zp false [30,51] [46] 0 1 (by decide)) u95 95),Z1358,Z1358⟩,⟨bk109.1.2.2.2.1,(zp false [17,20,54] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨Z172,(R (R (zp true [22,59] [32] 0 1 (by decide)) u60 60) u124 124),Z172,Z172⟩,⟨Z1018,(R (R (R (zp true [41,59,62] [] 0 0 (by decide)) u60 60) u63 63) u124 124),Z1018,Z1018⟩,⟨Z1777,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z1777,Z1777⟩,⟨Z2574,(zp false [24,29,51] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z343,(R (R (zp true [7,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z343,Z343⟩,⟨Z1130,(zp false [9,29] [40] 1 0 (by decide)),Z1130,Z1130⟩,⟨Z1987,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z1987,Z1987⟩,(R u64 (R u56 (zu 55 0 [54,53,63] (by decide)) 56) 64)⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u96 Z1232 96),(zp false [18,54] [46] 0 1 (by decide)),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2202,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2202,Z2202⟩,(m.conC 2 (by decide))⟩,⟨⟨(R Z774 u95 95),(R (R (zp true [21,37,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u96 (R u92 Z1456 92) 96),(zp false [51,54] [40] 1 0 (by decide)),(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨bk45.2.1.2.1.2.2,(zp false [17,29,53] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 29 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 41 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z883,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z883,Z883⟩,⟨(R Z1518 u95 95),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨bk49.1.1.1.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (R (zp true [59,62] [32] 0 1 (by decide)) u60 60) u63 63) u124 124),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1063,(zp false [3,33] [40] 1 0 (by decide)),Z1063,Z1063⟩,⟨Z1862,(zp false [5,20,23] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [33,53,54] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [11,19,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1153,(R (zp false [15,29] [46] 0 0 (by decide)) u16 16),Z1153,Z1153⟩,⟨Z2044,(zp false [9,20,53] [] 0 0 (by decide)),Z2044,Z2044⟩,bk49.2.2.2.1.1⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (zp true [14,25,59] [] 0 0 (by decide)) u60 60) u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1312,(zp false [23,29] [46] 0 1 (by decide)),Z1312,Z1312⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [15,30,33] [] 0 0 (by decide)) u16 16) u95 95),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 61 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z934,(R (zp true [26,37,62] [] 0 0 (by decide)) u63 63),Z934,Z934⟩,⟨(R u96 Z1556 96),(zp false [3,20,53] [] 0 0 (by decide)),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,29,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z276,(zp true [7,14,22] [] 0 0 (by decide)),Z276,Z276⟩,⟨Z1095,(zp false [6,9] [40] 1 0 (by decide)),Z1095,Z1095⟩,⟨bk45.1.1.2.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z393,(R (R (zp true [11,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z393,Z393⟩,⟨Z1175,(R (zp false [17,30] [40] 1 0 (by decide)) u95 95),Z1175,Z1175⟩,⟨Z2079,(zp false [9,51,57] [] 0 0 (by decide)),Z2079,Z2079⟩,(R (R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124) u126 126)⟩,⟨⟨Z613,(R (R (zp true [19,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z613,Z613⟩,⟨Z1338,(R (zp false [29,30] [40] 1 0 (by decide)) u95 95),Z1338,Z1338⟩,⟨bk107.2.1.2.2.1.2,(zp false [17,18,23] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z990,(R (zp true [35,41,62] [] 0 0 (by decide)) u63 63),Z990,Z990⟩,⟨Z1742,(zp false [5,6,17] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.2.2.2.1,(zp false [23,29,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z310,(R (zp true [7,22,62] [] 0 0 (by decide)) u63 63),Z310,Z310⟩,⟨Z1111,(zp false [6,53] [46] 0 1 (by decide)),Z1111,Z1111⟩,⟨Z1969,(zp false [6,18,54] [] 0 0 (by decide)),Z1969,Z1969⟩,(R u56 (zu 54 0 [55,38,22] (by decide)) 56)⟩,⟨⟨Z455,(R (R (R (zp true [13,19,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z455,Z455⟩,⟨Z1202,(zp false [18,24] [46] 0 1 (by decide)),Z1202,Z1202⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u95 95),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u64 (R u62 (zu 61 0 [63,57,29] (by decide)) 62) 64)⟩,⟨⟨(R Z697 u16 16),(R (R (R (zp true [19,59,62] [] 0 0 (by decide)) u60 60) u63 63) u124 124),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1385 u28 28),(R (zp false [30,54] [46] 0 1 (by decide)) u95 95),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [17,23,30] [] 0 0 (by decide)) u95 95),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨Z183,(R (R (zp true [25,59] [16] 1 0 (by decide)) u60 60) u124 124),Z183,Z183⟩,⟨Z1022,(zp false [3,6] [46] 0 1 (by decide)),Z1022,Z1022⟩,⟨Z1781,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z1781,Z1781⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [29,30,39] [] 0 0 (by decide)) u95 95),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z348,(R (R (zp true [7,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z348,Z348⟩,⟨Z1137,(zp false [9,51] [40] 1 0 (by decide)),Z1137,Z1137⟩,⟨Z1991,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z1991,Z1991⟩,(R u56 (zu 55 0 [54,51,39] (by decide)) 56)⟩,⟨⟨(R Z511 u78 78),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u96 Z1244 96),(zp false [20,23] [46] 0 1 (by decide)),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2206,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u96 Z809 96),(R (R (R (zp true [21,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1468,(zp false [53,54] [46] 0 1 (by decide)),Z1468,Z1468⟩,⟨bk109.2.2.1.1.1,(zp false [17,51,53] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 33 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
