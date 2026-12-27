import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s35501 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 846754800640425998) (lf 57349)) (node (lf 123705863954585) (lf 918813493921284112) (lf 7231970451485188653106) (lf 123705863954585)) (node (lf 4094074925) (lf 1008893184392462366) (lf 4094074925) (lf 4094074925)) (node (lf 123709890961569) (lf 846767995786592294) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 84122371432583) (lf 3408225) (lf 882786896194338836) (lf 84122371432583)) (node (lf 57727112224777) (lf 8265096187314162008080) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 9372062974519473537064) (lf 1646665) (lf 1646665)) (node (lf 13282196222757367775272) (lf 87970057420808) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 113809185431687) (lf 89620801110044) (lf 8560036937906308562980) (lf 113809185431687)) (node (lf 1433647) (lf 1143997876691959832) (lf 1433647) (lf 1433647)) (node (lf 1071978770998051014) (lf 1144024264971190324) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 639588118269378572) (lf 1990771) (lf 1990771))) (node (node (lf 10268893331) (lf 109964249595956) (lf 8781496947082539794470) (lf 10268893331)) (node (lf 33538930286629) (lf 1008901980485435420) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510288969) (lf 950352988990685192) (lf 6510288969) (lf 6510288969)) (node (lf 8523735103) (lf 76971183046668) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1335443) (lf 3178809) (lf 6272631656766815633428) (lf 1335443)) (node (lf 1466531) (lf 9371657637358869921808) (lf 1071961172301299768) (lf 1466531)) (node (lf 12819292335) (lf 9371864810638310735902) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 1098994318964588586) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 3482023) (lf 1098968479770247204) (lf 1138699)) (node (lf 10994466657705893576714) (lf 1008889885857382424) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 972888033719779464) (lf 8264961094718503436332) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449976939) (lf 6936723444023752441864) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 123158389325852) (lf 90165322580004) (lf 9346855575561)) (node (lf 61026049810447) (lf 9371864807339775852568) (lf 61026049810447) (lf 61026049810447)) (node (lf 696403) (lf 7822338321638029361206) (lf 696403) (lf 696403)) (node (lf 1117027414004498644) (lf 738678309214519308) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 84628054252196339615170568) (lf 1144014371850010678) (lf 8560090984400371990570) (lf 84628054252196339615170568)) (node (lf 34638441930791) (lf 918844280247222300) (lf 34638441930791) (lf 34638441930791)) (node (lf 9150593986187708924056) (lf 1004396184787566604) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3318163) (lf 1044912086343680012) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 7010528441314304147476) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 8264916043329066860560) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1556668) (lf 9371720700947792756776) (lf 1556668) (lf 1556668)) (node (lf 7315693605) (lf 129757338239032) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957921293) (lf 3441023) (lf 1071950180540858410) (lf 24740957921293)) (node (lf 59926672416811) (lf 756688303771942936) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162629) (lf 9371900847131911159852) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 1044909887320358920) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 88520417992845) (lf 92363473453096) (lf 1062939679261130788) (lf 88520417992845)) (node (lf 1071961176664260774) (lf 900806791724777500) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834406084) (lf 9371864833728054919240) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783927) (lf 6567779557548658819084) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 1008919579315667022) (lf 9003074050948594499626) (lf 1269787)) (node (lf 66524279136281) (lf 1144030862041055260) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728715) (lf 1044957719029415956) (lf 1728715) (lf 1728715)) (node (lf 3375385) (lf 720657313769357326) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134610055) (lf 3293521) (lf 6936777493816350752788) (lf 10134610055)) (node (lf 1384489) (lf 1116971880478572560) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 9371765736944066543656) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 630578719991365640) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046280383705464964) (lf 1144021517400522768) (lf 1062952876890751036) (lf 7527046280383705464964)) (node (lf 59927477723149) (lf 9371720692151699734552) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306960629901) (lf 9150503890549486485550) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718439) (lf 846751502105542664) (lf 17114718439) (lf 17114718439))) (node (node (lf 29139004497941) (lf 1008900880973791267) (lf 846767993437683750) (lf 29139004497941)) (node (lf 11289920813158069854242) (lf 1144006672784883740) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1777815) (lf 9150593979034708475980) (lf 1777815) (lf 1777815)) (node (lf 136905708339416) (lf 765688905688498188) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1302559) (lf 6420151563962208682000) (lf 103359462211632) (lf 1302559)) (node (lf 16845873331) (lf 7527046288075924013086) (lf 16845873331) (lf 16845873331)) (node (lf 6241755165) (lf 116009483042852) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 8781388847497343172622) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3178801) (lf 855761999895183374) (lf 1106053)) (node (lf 10805780625) (lf 1116971880478375952) (lf 8707746006181656166450) (lf 10805780625)) (node (lf 1548461) (lf 7527091324072197799966) (lf 1548461) (lf 1548461)) (node (lf 123709958095008) (lf 950357389318963242) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 84122371432581) (lf 3539297) (lf 9003056024455457079316) (lf 84122371432581)) (node (lf 57728185999369) (lf 9371954874934276915216) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 7600842279266732589100) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257833) (lf 6125057697579801018376) (lf 15638257833) (lf 15638257833))) (node (node (lf 96217938911371) (lf 107214061027356) (lf 6567806592340562624548) (lf 96217938911371)) (node (lf 61026184060971) (lf 9150404799263056248856) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092016033906830) (lf 1144026463994478644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 6124985642184786214924) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546515) (lf 123156241842228) (lf 801734195516145706) (lf 10671546515)) (node (lf 64325255864357) (lf 109955995041820) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973286937) (lf 122604673761288) (lf 5973286937) (lf 5973286937)) (node (lf 1148555360443678942) (lf 1098955282677366796) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 872488965) (lf 3178813) (lf 6936714443421567451156) (lf 872488965)) (node (lf 88255274414894044227608610) (lf 7379454313390888255504) (lf 882808886426894396) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 8265096195010743402526) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 116011093688368) (lf 1925283) (lf 1925283))) (node (node (lf 2885804043) (lf 3187075) (lf 846768000148668454) (lf 2885804043)) (node (lf 10994736874783047434250) (lf 6346391613663047041048) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1044953874296242312) (lf 8265042159511796252716) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16846266603) (lf 8560036922513145774088) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361898505) (lf 107212987334686) (lf 801730897383931940) (lf 44531361898505)) (node (lf 91277957943850287122137102) (lf 9371873814539030609944) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728659) (lf 7822347328837284118582) (lf 1728659) (lf 1728659)) (node (lf 134706416615636) (lf 87970325921804) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 84122774184073) (lf 954873083104755784) (lf 1062942977796014122) (lf 84122774184073)) (node (lf 93696104730989123407757334) (lf 1144024264971190300) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 679963) (lf 1004406080392364044) (lf 679963) (lf 679963)) (node (lf 3227913) (lf 7231970430594467725324) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3424585) (lf 8781415872393642328084) (lf 13221601413)) (node (lf 100617059377319) (lf 6715398548333900709904) (lf 100617059377319) (lf 100617059377319)) (node (lf 1540256) (lf 8264925063722461151272) (lf 1540256) (lf 1540256)) (node (lf 15906709733) (lf 1098994320172548156) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000833945388945089052676) (lf 878285499884830736) (lf 103364830920752) (lf 81000833945388945089052676)) (node (lf 33538124898317) (lf 8264898033328603856920) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939109294114947140) (lf 819750793317351470) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676941) (lf 801715505831755784) (lf 15906676941) (lf 15906676941))) (node (node (lf 79724123619464) (lf 900827139132686376) (lf 846766895268331556) (lf 79724123619464)) (node (lf 26941189365801) (lf 1008893184392282140) (lf 26941189365801) (lf 26941189365801)) (node (lf 9003002017000365523092) (lf 8265096218100487585864) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440295481) (lf 7231862344203410636812) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10671579283) (lf 1008922877850550356) (lf 882803388063301680) (lf 10671579283)) (node (lf 11511025036863824265240) (lf 6346436652957855711262) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1663131) (lf 122606956314666) (lf 1663131) (lf 1663131)) (node (lf 3522841) (lf 8707529813608332689422) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13356032135) (lf 3473749) (lf 9002812830075578630164) (lf 13356032135)) (node (lf 57727112241189) (lf 7822239221555506102288) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 7822338313941447966760) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 639585917098639368) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 878294296514854936) (lf 1062953976402378814) (lf 1171471)) (node (lf 103915460059277) (lf 7527055291976643887128) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062970472097464460) (lf 8265096203806836424750) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718383) (lf 9002857859474782650376) (lf 17114718383) (lf 17114718383))) (node (node (lf 117108257235091) (lf 1116987276527599660) (lf 801731996895559718) (lf 117108257235091)) (node (lf 16308953267) (lf 900814488306286620) (lf 16308953267) (lf 16308953267)) (node (lf 1827015) (lf 9150539936938691559502) (lf 1827015) (lf 1827015)) (node (lf 17114816747) (lf 7010528436916257636364) (lf 17114816747) (lf 17114816747))) (node (node (lf 10551960982613777367054) (lf 7526956208386795044880) (lf 1098981670956531760) (lf 10551960982613777367054)) (node (lf 12819194011) (lf 9371720695450234617886) (lf 12819194011) (lf 12819194011)) (node (lf 14832804045) (lf 1004407181514620964) (lf 14832804045) (lf 14832804045)) (node (lf 3260709) (lf 8781397854696597929998) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 747685509006147604) (lf 1597573)) (node (lf 1008894837821472912) (lf 6420178585559972954128) (lf 9003074055346641010738) (lf 1008894837821472912)) (node (lf 69823216672799) (lf 7527172388865490616350) (lf 69823216672799) (lf 69823216672799)) (node (lf 876647) (lf 950363986388828202) (lf 876647) (lf 876647))) (node (node (lf 110512261177481) (lf 3309929) (lf 90170691289124) (lf 110512261177481)) (node (lf 128104447402121) (lf 774702701744455704) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 9371729710346070769708) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241449) (lf 738665109437841416) (lf 15638241449) (lf 15638241449))) (node (node (lf 113811198828687) (lf 107214597963804) (lf 765702101975515172) (lf 113811198828687)) (node (lf 34637904994319) (lf 7822320290746845429784) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412361) (lf 1008922871206674484) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056519836713138) (lf 666609714423037964) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 139648916504628) (lf 882798990016774186) (lf 12282159239)) (node (lf 64325524299797) (lf 136347495333916) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711885013) (lf 74773166686216) (lf 16711885013) (lf 16711885013)) (node (lf 1040505) (lf 7231925394598193938444) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1409392645) (lf 3244351) (lf 9002749779680795328532) (lf 1409392645)) (node (lf 125905424130181) (lf 8264898028930557345808) (lf 1062952873400860732) (lf 125905424130181)) (node (lf 17114325175) (lf 9371954882630858309662) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 122607492333618) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3416479) (lf 93469226172458) (lf 13624254603)) (node (lf 11745452171) (lf 7526983234382605828120) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 8265060173910305767468) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 7010528434717234380808) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398541) (lf 954870333990141982) (lf 801730898994544676) (lf 44533509398541)) (node (lf 105015105904783) (lf 9150593950447406153752) (lf 105015105904783) (lf 105015105904783)) (node (lf 102762089264516544363790356) (lf 9150539923744552026166) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523800631) (lf 87970326118412) (lf 8523800631) (lf 8523800631))) (node (node (lf 119307280490633) (lf 1144024267454660680) (lf 846770193803214890) (lf 119307280490633)) (node (lf 1107989974220161174) (lf 1117004865827602460) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827037) (lf 1004392886386851854) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 8781496932788888633356) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3457357) (lf 846758097833033748) (lf 1105927)) (node (lf 100617059360903) (lf 9150368766067990708240) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 954855485616848936) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 6051162634893771505672) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787531) (lf 878297594512916496) (lf 127554087092272) (lf 112709673787531)) (node (lf 26941055082509) (lf 774702702281457688) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 954858784151732270) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 846751500763332616) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 1116985077504344104) (lf 9002857874867945439268) (lf 3422724115)) (node (lf 11215841098488869093392) (lf 783718697226534940) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 680007) (lf 9372062992111659581512) (lf 680007) (lf 680007)) (node (lf 8121032761) (lf 8781388846397831544844) (lf 8121032761) (lf 8121032761))) (node (node (lf 1269899) (lf 1117015865977405536) (lf 103358120001584) (lf 1269899)) (node (lf 11511308765289750265880) (lf 7527028273677414498334) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510321749) (lf 14966587448) (lf 6510321749) (lf 6510321749)) (node (lf 3473693) (lf 855771899660582926) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926016521) (lf 3424599) (lf 81369229623316) (lf 40134926016521)) (node (lf 31338833174537) (lf 7527172381168909221904) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 7822347321140702724136) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 6051198663690790535176) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863553039) (lf 900827138058944536) (lf 134151156957264) (lf 43433863553039)) (node (lf 130304812884133) (lf 9371729699350954491928) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028331806735) (lf 9371954891426951331886) (lf 61028331806735) (lf 61028331806735)) (node (lf 9372022478413690945710) (lf 1062924286098538504) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 116558434312338) (lf 107214061076526) (lf 1044926379994841126) (lf 116558434312338)) (node (lf 31339638579221) (lf 1116987273641295900) (lf 31339638579221) (lf 31339638579221)) (node (lf 1630359) (lf 9371954912317672259668) (lf 1630359) (lf 1630359)) (node (lf 1007725) (lf 8707628891700623392780) (lf 1007725) (lf 1007725))) (node (node (lf 105014031999119) (lf 9371630615761105649680) (lf 1099005860212703280) (lf 105014031999119)) (node (lf 855787295240175770) (lf 8264925058224903012382) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1040479) (lf 1098994318561935396) (lf 1040479) (lf 1040479)) (node (lf 3211559) (lf 846754799298150414) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 87970862792724) (lf 1597575)) (node (lf 417827) (lf 7526983229984559317008) (lf 1062952873400696888) (lf 417827)) (node (lf 1564855) (lf 9371846796239801221150) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 1044951123436044330) (lf 1990885) (lf 1990885))) (node (node (lf 7379454313395251101828) (lf 3244397) (lf 855774099891798052) (lf 7379454313395251101828)) (node (lf 1044928033423917192) (lf 900803493189877784) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668906181) (lf 1008900880973856812) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638012073) (lf 8707601867903835865096) (lf 15638012073) (lf 15638012073))) (node (node (lf 7600842271574581174410) (lf 113262784528412) (lf 801730896981262372) (lf 7600842271574581174410)) (node (lf 25841409253391) (lf 7600977376260437671960) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388905489) (lf 1144037459110920244) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528305913909) (lf 8559955859918876213260) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 31337759285257) (lf 1008906383028650038) (lf 1098971775351783466) (lf 31337759285257)) (node (lf 93091568025198314593222676) (lf 954863182198259740) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101272217) (lf 1004384090159480844) (lf 15101272217) (lf 15101272217)) (node (lf 3162371) (lf 846753699786588172) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 765693303735009300) (lf 4630683653)) (node (lf 1026913085091496068) (lf 6715389541134645952528) (lf 9003074060844199149628) (lf 1026913085091496068)) (node (lf 105015642808479) (lf 7527046293573482151976) (lf 105015642808479) (lf 105015642808479)) (node (lf 7047258181) (lf 1099000916571226162) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3539325) (lf 882798996190953514) (lf 11476885643)) (node (lf 1417261) (lf 9150296712871999160344) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 9150512896649229615148) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 846751500763267080) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605750796) (lf 1144021518340046878) (lf 846766893926121508) (lf 10035389090457605750796)) (node (lf 131404458746023) (lf 774706000279355420) (lf 131404458746023) (lf 131404458746023)) (node (lf 134704738771093) (lf 9372062982216054931510) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130743) (lf 1098966279404814348) (lf 16712130743) (lf 16712130743))) (node (node (lf 972865490711134356) (lf 1008918479804039244) (lf 9002857878166480322602) (lf 972865490711134356)) (node (lf 31339772813337) (lf 1117005965339246620) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 1044957718626762766) (lf 1810587) (lf 1810587)) (node (lf 3408145) (lf 8707745985290935238668) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597689991) (lf 3440975) (lf 1062930883168043028) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 918813493921480720) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115941660810297348) (lf 7379517376979811090472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 6567671468958578475016) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 927848735286345744) (lf 97867272749106) (lf 112711552868493)) (node (lf 59926672416781) (lf 7600833261072361553944) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 7822239238048180518958) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503584176538181550126) (lf 1062924286098341896) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7748434236364146507923) (lf 107213926858796) (lf 9003074047650059616292) (lf 7748434236364146507923)) (node (lf 1369121227842846736) (lf 918826688060915740) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1777875) (lf 9371873843126332932172) (lf 1777875) (lf 1777875)) (node (lf 1121531563521933528) (lf 6567788564747913576460) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10478164998020038606868) (lf 684626310076760080) (lf 129749620293680) (lf 10478164998020038606868)) (node (lf 12819341467) (lf 9371702681051725103134) (lf 12819341467) (lf 12819341467)) (node (lf 6241820749) (lf 116009482977316) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 6272631653468280750094) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605864921497911300) (lf 3391835) (lf 8707709960891962720276) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 8265060158517142978576) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512007) (lf 9150539916047970631720) (lf 13490512007) (lf 13490512007)) (node (lf 13282196222757368004680) (lf 6936642379230459625480) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 96216999387275) (lf 1008913529116033048) (lf 6567788577942053109796) (lf 96216999387275)) (node (lf 1062952877763674276) (lf 927825091356950552) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929432590) (lf 1116992771199516724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15973843176) (lf 639588116121894924) (lf 15973843176) (lf 15973843176))) (node (node (lf 2080579607) (lf 918841538044854318) (lf 7231970444888118886438) (lf 2080579607)) (node (lf 64325524299827) (lf 900815587817930780) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510288981) (lf 950337595827666952) (lf 6510288981) (lf 6510288981)) (node (lf 892989) (lf 76969572433932) (lf 892989) (lf 892989))) (node (node (lf 8191210140627843072142) (lf 783705503086903312) (lf 855781789896474674) (lf 8191210140627843072142)) (node (lf 1126003272882405530) (lf 900806791724957726) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2089183) (lf 122606686961702) (lf 2089183) (lf 2089183)) (node (lf 3326247) (lf 8707664921597154050062) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90119) (lf 3260715) (lf 8560136005003482988558) (lf 90119)) (node (lf 10805829777) (lf 927820693310242832) (lf 9002857882564526833714) (lf 10805829777)) (node (lf 4094074909) (lf 1116979577059967006) (lf 4094074909) (lf 4094074909)) (node (lf 123709958095064) (lf 1004406082137194534) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 92918464454791) (lf 3440993) (lf 8707745989688981749780) (lf 92918464454791)) (node (lf 31339370061833) (lf 9150539902853831098384) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453641) (lf 783720896652492844) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196222757233557544) (lf 87970057486344) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 96217938927759) (lf 107212987154460) (lf 8781397866791225835556) (lf 96217938927759)) (node (lf 26941189349415) (lf 7379517368183718068248) (lf 26941189349415) (lf 26941189349415)) (node (lf 999912930287337614) (lf 954875276826345524) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 9002650696090946486284) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671562903) (lf 112163272884276) (lf 9002857875967457067046) (lf 10671562903)) (node (lf 33538930286613) (lf 1116988373152940060) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120967257) (lf 122604673695752) (lf 8120967257) (lf 8120967257)) (node (lf 115457101795695841518534718) (lf 1044912086343614476) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3211577) (lf 738671705970737172) (lf 1597587)) (node (lf 1351717) (lf 6346436645261274316816) (lf 1098982770468175928) (lf 1351717)) (node (lf 12819292319) (lf 7822347315643144585246) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 122607492284464) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3252619) (lf 765703206855852070) (lf 1006739467)) (node (lf 10994736874783114616866) (lf 1116976278524887064) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1044945627757707400) (lf 9150404810258172526636) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742763) (lf 7010510420318724866056) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854093) (lf 136352529055772) (lf 1044925280483147812) (lf 26939175854093)) (node (lf 61027123585063) (lf 7822347312344609701912) (lf 61027123585063) (lf 61027123585063)) (node (lf 1745107) (lf 8265060179407863906358) (lf 1745107) (lf 1745107)) (node (lf 136355885498596) (lf 765699906978791436) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10330573028832560988168) (lf 1144021519950659638) (lf 8707664936990316838954) (lf 10330573028832560988168)) (node (lf 31339772698647) (lf 954873077803057180) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 116007872364556) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 1062926485121597452) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 7231889370199221420052) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 9150359758868735950864) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12752224416) (lf 6715398561528040243240) (lf 12752224416) (lf 12752224416)) (node (lf 7852564549) (lf 130856849883192) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143965709) (lf 3473791) (lf 1098971778305130538) (lf 42333143965709)) (node (lf 33538124898341) (lf 6715371531134182948888) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388872717) (lf 9150593961442522431532) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 1062924286098276360) (lf 15906726093) (lf 15906726093))) (node (node (lf 88520417992841) (lf 107213658423336) (lf 1071946878650089508) (lf 88520417992841)) (node (lf 1071952929991475342) (lf 918821190502694940) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8117540287063797563540) (lf 7822347338732888768584) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577781943) (lf 738667308461096972) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080612379) (lf 1117005970372755534) (lf 9003083058147849257002) (lf 2080612379)) (node (lf 31339638497305) (lf 1117015860944044060) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056403) (lf 1099000914557960212) (lf 2056403) (lf 2056403)) (node (lf 3408153) (lf 6051198666989325418510) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3375445) (lf 7010564470111323176980) (lf 11208351879)) (node (lf 26940786663461) (lf 1143993478645448720) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377247941) (lf 7822320299542938452008) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 8559919828922833928200) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891648401546) (lf 107212584484888) (lf 1071960076145508412) (lf 918828891648401546)) (node (lf 103915460059301) (lf 783709901536215064) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472097464516) (lf 9371864819434403758126) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911055) (lf 8560136001704948105224) (lf 16040911055) (lf 16040911055))) (node (node (lf 46731190542357) (lf 1008900885470511148) (lf 91264834207782) (lf 46731190542357)) (node (lf 92487031301390908245950482) (lf 783720896249823260) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728711) (lf 9371954907919625748556) (lf 1728711) (lf 1728711)) (node (lf 136905574121688) (lf 6567806579146423091212) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10551960965571011592206) (lf 684626311687372816) (lf 1044938474622779440) (lf 10551960965571011592206)) (node (lf 12684976283) (lf 7822194193255813709854) (lf 12684976283) (lf 12684976283)) (node (lf 761885) (lf 122606552809508) (lf 761885) (lf 761885)) (node (lf 3178789) (lf 747675606690611214) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 8707718964792682594318) (lf 1138821)) (node (lf 123705863905425) (lf 1143993478645252112) (lf 1044932977064804402) (lf 123705863905425)) (node (lf 1564735) (lf 8264961087021922041886) (lf 1564735) (lf 1564735)) (node (lf 123709958062240) (lf 116009885696042) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 92918464454789) (lf 3178857) (lf 9003074038853966594068) (lf 92918464454789)) (node (lf 89464347790445215167578120) (lf 9372062961325334003728) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 57729796874249) (lf 7822203208151649861676) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915945) (lf 6272631650169745866760) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 96217938911367) (lf 10939170844) (lf 765702100364902436) (lf 96217938911367)) (node (lf 34637904994343) (lf 9371765728147973521432) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523156041) (lf 1008919572671742004) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846348531) (lf 6272559594774731063308) (lf 16846348531) (lf 16846348531))) (node (node (lf 12282159251) (lf 123158389325876) (lf 93462246850602) (lf 12282159251)) (node (lf 64325255864341) (lf 112155286732828) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120901657) (lf 950362884595482632) (lf 8120901657) (lf 8120901657)) (node (lf 1148555360443547838) (lf 801717703244398604) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1409359877) (lf 3244349) (lf 7010501419716539875348) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 7527028265980833103888) (lf 8560172059089269456956) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 9150539910550412492830) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 122608163455024) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3219847) (lf 91270203179046) (lf 9597722763)) (node (lf 11745468587) (lf 6420178589958019465240) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 9150485875051465343020) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 765686706665242632) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398543) (lf 900827138461597726) (lf 6936777502612443775012) (lf 44533509398543)) (node (lf 105015105904807) (lf 8265096191712208519192) (lf 105015105904807) (lf 105015105904807)) (node (lf 1744981) (lf 9150512902146787754038) (lf 1744981) (lf 1744981)) (node (lf 136355885383892) (lf 846764700271607820) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 88520954929289) (lf 954873085252239432) (lf 1098971775351849002) (lf 88520954929289)) (node (lf 105015642841255) (lf 927853678659469340) (lf 105015642841255) (lf 105015642841255)) (node (lf 614427) (lf 1062972117002059788) (lf 614427) (lf 614427)) (node (lf 3293449) (lf 846753701128798220) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 9002776801278559600660) (lf 11074183301)) (node (lf 127005338443943) (lf 7379481334988652527632) (lf 127005338443943) (lf 127005338443943)) (node (lf 565315) (lf 9150368779262130241576) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 5239505895649074839560) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017446539126980612) (lf 107212047613968) (lf 104464342564912) (lf 81000834017446539126980612)) (node (lf 59927477723179) (lf 9150341748868272947224) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344237589254090412032012) (lf 900815587817979950) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676909) (lf 8560090965708674318344) (lf 15906676909) (lf 15906676909))) (node (node (lf 87970662170764) (lf 927848736896958504) (lf 8560136017098110894116) (lf 87970662170764)) (node (lf 26941189365777) (lf 1116979577059786780) (lf 26941189365777) (lf 26941189365777)) (node (lf 729159) (lf 9150539933640156676168) (lf 729159) (lf 729159)) (node (lf 8121131113) (lf 738667310071709708) (lf 8121131113) (lf 8121131113))) (node (node (lf 10671579275) (lf 1117009266760155220) (lf 1044932977064558640) (lf 10671579275)) (node (lf 11511308765289750364200) (lf 6420223629252828135454) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 2056347) (lf 14966587440) (lf 2056347) (lf 2056347)) (node (lf 3375389) (lf 747685508603494414) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3490133) (lf 846758097833099284) (lf 1122313)) (node (lf 31339370061863) (lf 8264961079325340647440) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412634141899923931268) (lf 8265060171711282511912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 6936615357632695353352) (lf 16577847527) (lf 16577847527))) (node (node (lf 43431850270727) (lf 878296495538143256) (lf 1071964474192019524) (lf 43431850270727)) (node (lf 130304812884139) (lf 7600842268271616311320) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707854107422429315212) (lf 9150539919346505515054) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040714415) (lf 855758701360300040) (lf 16040714415) (lf 16040714415))) (node (node (lf 117108257235077) (lf 1116999921515298860) (lf 846767993437749286) (lf 117108257235077)) (node (lf 1089971177395601554) (lf 918828887084204060) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023647) (lf 9371900865823608832078) (lf 2023647) (lf 2023647)) (node (lf 2089211) (lf 7231889365801174908940) (lf 2089211) (lf 2089211))) (node (node (lf 86441664369572064459407374) (lf 7822104113566684741648) (lf 1062953972912341040) (lf 86441664369572064459407374)) (node (lf 16845889707) (lf 783713200071098398) (lf 16845889707) (lf 16845889707)) (node (lf 123160135106764) (lf 1044957720103157796) (lf 123160135106764) (lf 123160135106764)) (node (lf 3309861) (lf 6936741461720796839950) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3195187) (lf 765699907515662356) (lf 1138823)) (node (lf 303139) (lf 711647909451644944) (lf 882808885621522488) (lf 303139)) (node (lf 69823216607263) (lf 7822320294045380313118) (lf 69823216607263) (lf 69823216607263)) (node (lf 942183) (lf 1004407181917274154) (lf 942183) (lf 942183))) (node (node (lf 110512261243017) (lf 3342697) (lf 801730904363253796) (lf 110512261243017)) (node (lf 128104447385737) (lf 783709901133414424) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 819749693805723692) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899561) (lf 6936714436824497684488) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 6420178585566483398790) (lf 109962102112284) (lf 8560054952304818077732) (lf 6420178585566483398790)) (node (lf 61027123601455) (lf 8265042148516679974936) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535523123217) (lf 1117009263874179124) (lf 44535523123217) (lf 44535523123217)) (node (lf 2007157) (lf 6936642381429482881036) (lf 2007157) (lf 2007157))) (node (node (lf 6715326495144419672198) (lf 139651063988276) (lf 93463857463338) (lf 6715326495144419672198)) (node (lf 64324987297813) (lf 139646432870428) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368537) (lf 122604673957896) (lf 14564368537) (lf 14564368537)) (node (lf 1040481) (lf 8560090967907697573900) (lf 1040481) (lf 1040481)))) (node (node (node (lf 2483134469) (lf 3277119) (lf 747678905225494548) (lf 2483134469)) (node (lf 774711505958748292) (lf 9150341744470226436112) (lf 1071960072789819452) (lf 774711505958748292)) (node (lf 12819226783) (lf 9372062969021915398174) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1004407182454145074) (lf 1876069) (lf 1876069))) (node (node (lf 10403045515) (lf 3441021) (lf 93469226237994) (lf 10403045515)) (node (lf 15772016811) (lf 7600770210677578252312) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 9150503889449974857772) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 765686708812726280) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398537) (lf 1008895937332641822) (lf 8707664933691781955620) (lf 44533509398537)) (node (lf 131404458746027) (lf 9371954879332323426328) (lf 131404458746027) (lf 131404458746027)) (node (lf 102762974726248130400632852) (lf 9371900852629469298742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130803) (lf 1044923083876270092) (lf 16712130803) (lf 16712130803))) (node (node (lf 119307817394313) (lf 1144024269602144328) (lf 8560136020396645777450) (lf 119307817394313)) (node (lf 1107986125593821334) (lf 1144026463994478620) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810643) (lf 950352989393338382) (lf 1810643) (lf 1810643)) (node (lf 3293453) (lf 9002857861673805905932) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006706695) (lf 3539277) (lf 855765297221992468) (lf 1006706695)) (node (lf 127005875364007) (lf 9371729694952907980816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 1008898681950601256) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 6124949611188743929864) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835723) (lf 900809545336029200) (lf 129753110380592) (lf 112711552835723)) (node (lf 59926672416805) (lf 6715389545532692463640) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114897932) (lf 1008901980485484590) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438094895) (lf 855758700152291336) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10134659219) (lf 1116999921246863400) (lf 8707718976887310499876) (lf 10134659219)) (node (lf 1369121227842879528) (lf 92362466721820) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 581655) (lf 7822347340931912024140) (lf 581655) (lf 581655)) (node (lf 113643491687329514818043960) (lf 9002749775282748817420) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 33537050976269) (lf 1144037463741677664) (lf 104457765847088) (lf 33537050976269)) (node (lf 11511308765289616048152) (lf 7822176178857304195102) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510321741) (lf 1004393987374891044) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 87970460336142) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134926082057) (lf 3473751) (lf 1062930883168108564) (lf 40134926082057)) (node (lf 57728185999399) (lf 7822320286348798918672) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 8265069178910537269288) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 6272559592575707807752) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863667727) (lf 918841536568459288) (lf 1071986464424575084) (lf 43433863667727)) (node (lf 130303739076749) (lf 819738698689445912) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 9372062977818008420398) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960233) (lf 1071931485487497224) (lf 16040960233) (lf 16040960233))) (node (node (lf 116558232961156) (lf 819750800632234030) (lf 1062940778772758566) (lf 116558232961156)) (node (lf 64325255864371) (lf 1144008871808172060) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023575) (lf 9372062998708729348180) (lf 2023575) (lf 2023575)) (node (lf 8255283261) (lf 8781415867995595816972) (lf 8255283261) (lf 8255283261))) (node (node (lf 8191075032088930599054) (lf 711647907975233552) (lf 1099008059235991600) (lf 8191075032088930599054)) (node (lf 1126004373065187498) (lf 9150368773764572102686) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778271) (lf 1099000915631702052) (lf 778271) (lf 778271)) (node (lf 3227943) (lf 78070694674446) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 1062937482922655764) (lf 1204363)) (node (lf 1351843) (lf 7822131135164449013776) (lf 1071960072789655608) (lf 1351843)) (node (lf 1564847) (lf 7600977379558972555294) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 1062965521945559082) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793297612932) (lf 3309933) (lf 90170691551268) (lf 7379454317793297612932)) (node (lf 127554691580040) (lf 918817891967795224) (lf 127554691580040) (lf 127554691580040)) (node (lf 128106595131529) (lf 1116987273641361452) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 6272640657369000624136) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7600842271574581174406) (lf 116559171977244) (lf 90163711967268) (lf 7600842271574581174406)) (node (lf 61026049810471) (lf 7822338305145354944536) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395921) (lf 1144050653250650164) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852433461) (lf 8707529812508821061644) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330428896601853558792) (lf 1008913531129298998) (lf 801734195918815274) (lf 10330428896601853558792)) (node (lf 1499191) (lf 1008906378532012060) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 950349690724188172) (lf 16711885001) (lf 16711885001)) (node (lf 3187075) (lf 855760899175546892) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 6567806583544469602324) (lf 4630814725)) (node (lf 1026915284114751620) (lf 7379472327789397770256) (lf 9003083069142965534782) (lf 1026915284114751620)) (node (lf 140200551833759) (lf 7822194198753371848744) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258149) (lf 116011093688376) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3359103) (lf 93469226434602) (lf 13624500363)) (node (lf 26941055131685) (lf 9371657641756916432920) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 9371873825534146887724) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 855758700152225800) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605750792) (lf 774711505823563816) (lf 855774093315080228) (lf 10035389090457605750792)) (node (lf 131403384938639) (lf 783713199668314140) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 7822338331533634011208) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783987) (lf 6125057699778824273932) (lf 17114783987) (lf 17114783987))) (node (node (lf 972861642219094152) (lf 1117004870861127756) (lf 8707718980185845383210) (lf 972861642219094152)) (node (lf 66524279136309) (lf 1144027563506122780) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827019) (lf 1004392886789505044) (lf 1827019) (lf 1827019)) (node (lf 3457297) (lf 1071933684510752780) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 1071938082557001748) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 927820693310439440) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115943859833552900) (lf 7822239234749645635624) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 630578718380752904) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835717) (lf 1008913528579162128) (lf 127554087092280) (lf 112711552835717)) (node (lf 33538124849165) (lf 7822194189957278826520) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960629957) (lf 7822320302841473335342) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718443) (lf 1071931485487300616) (lf 17114718443) (lf 17114718443))) (node (node (lf 1220629) (lf 878301994438541356) (lf 765703199339659302) (lf 1220629)) (node (lf 1369121227708629008) (lf 954855485616750620) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1827033) (lf 8265096220299510841420) (lf 1827033) (lf 1827033)) (node (lf 136905708437736) (lf 747674507715854348) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10478164998020038606860) (lf 5829855753602429288464) (lf 134148203675696) (lf 10478164998020038606860)) (node (lf 16845889725) (lf 774706000816341022) (lf 16845889725) (lf 16845889725)) (node (lf 761941) (lf 122606552743972) (lf 761941) (lf 761941)) (node (lf 3440927) (lf 6567779558648170446862) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605869319544422404) (lf 3539291) (lf 8781496937186935144468) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 9150503874056812068880) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503843527) (lf 9371900844932887904296) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757368004648) (lf 666607517010395144) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 113809185431691) (lf 1116999920173121560) (lf 747687701855387684) (lf 113809185431691)) (node (lf 1062944631225090188) (lf 954846689523826712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644899552838074382) (lf 1144014369366392884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1949932) (lf 639588116658765836) (lf 1949932) (lf 1949932))) (node (node (lf 1677910023) (lf 1008913530592428078) (lf 846767994779959334) (lf 1677910023)) (node (lf 29140480991253) (lf 918829986595848220) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385289) (lf 1004380791356112904) (lf 5973385289) (lf 5973385289)) (node (lf 7852630077) (lf 846753699786522636) (lf 7852630077) (lf 7852630077))) (node (node (lf 8191210140077751713934) (lf 79168327090192) (lf 97861904039986) (lf 8191210140077751713934)) (node (lf 1126004372394033306) (lf 918821190502875166) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1826975) (lf 122606687027238) (lf 1826975) (lf 1826975)) (node (lf 3424553) (lf 846754799298215950) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 155655) (lf 3309867) (lf 8707709957593427836942) (lf 155655)) (node (lf 123705863954577) (lf 954842291477118992) (lf 882803388868755506) (lf 123705863954577)) (node (lf 4094009373) (lf 1144001175226843166) (lf 4094009373) (lf 4094009373)) (node (lf 1013431976714764448) (lf 116009885630506) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 92919001325703) (lf 3473761) (lf 9002893894868871446548) (lf 92919001325703)) (node (lf 57728186064937) (lf 9371900831738748370960) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874309) (lf 7379481350381815316524) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016103) (lf 87970057682952) (lf 16712016103) (lf 16712016103))) (node (node (lf 113810124972175) (lf 107213658325020) (lf 9002758795676143108132) (lf 113810124972175)) (node (lf 34637904994347) (lf 7527091320773662916632) (lf 34637904994347) (lf 34637904994347)) (node (lf 1071978770998050958) (lf 1008918473160097844) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 720657313635139596) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893319) (lf 113262784528436) (lf 882796791798988838) (lf 10268893319)) (node (lf 64325524332597) (lf 1144009971319816220) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510288921) (lf 1004400582565707784) (lf 6510288921) (lf 6510288921)) (node (lf 140204578889967) (lf 1062926485121531916) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 7158066364012550996100) (lf 3227961) (lf 6567779561946705330196) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 6420223621556246741008) (lf 1099008059235991608) (lf 29140078370853)) (node (lf 17114325175) (lf 8265069173412979130398) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 14160429104) (lf 1990891) (lf 1990891))) (node (node (lf 2885787659) (lf 3424633) (lf 91270202916902) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 1143997876691763224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262138234951729288) (lf 9371765739143089799212) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 7231871349203642138632) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361898509) (lf 139648916504604) (lf 1062939679261065252) (lf 44531361898509)) (node (lf 61026049777679) (lf 8265069170114444247064) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728707) (lf 9150503894947532996662) (lf 1728707) (lf 1728707)) (node (lf 136355885498580) (lf 87970325856268) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 10330573028832560971784) (lf 918844288233209928) (lf 9002812842170206535722) (lf 10330573028832560971784)) (node (lf 34638307680295) (lf 1008916274136809500) (lf 34638307680295) (lf 34638307680295)) (node (lf 761883) (lf 122604942131212) (lf 761883) (lf 761883)) (node (lf 3178761) (lf 1071933684510556172) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3375433) (lf 8560054943508725055508) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 9371720687753653223440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12752224416) (lf 7379481348182792060968) (lf 12752224416) (lf 12752224416)) (node (lf 7852564517) (lf 134155384815672) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217707533) (lf 3506559) (lf 97867272699952) (lf 42334217707533)) (node (lf 24741897609229) (lf 7527028270378879615000) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 9371954890327439704108) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726061) (lf 6936777487219280986120) (lf 15906726061) (lf 15906726061))) (node (node (lf 88520417976457) (lf 819747502097350696) (lf 1098968476816965668) (lf 88520417976457)) (node (lf 1071961176664260750) (lf 927828389891653660) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002018649834406036) (lf 8265069196502723313736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372063017957968363702) (lf 6936714439023520940044) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1946378259) (lf 1144027568137027662) (lf 97860293378096) (lf 1946378259)) (node (lf 66524279119897) (lf 1144037459110920220) (lf 66524279119897) (lf 66524279119897)) (node (lf 1728667) (lf 122606553661476) (lf 1728667) (lf 1728667)) (node (lf 3424537) (lf 666610813397794830) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3391829) (lf 801722102901522452) (lf 13355835527)) (node (lf 31338833174565) (lf 7379517363785671557136) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747289221) (lf 8265042157312772997160) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 8781280757807751200776) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891447050372) (lf 734173610880778264) (lf 1098981673909780540) (lf 918828891447050372)) (node (lf 95119232770189) (lf 6715398552731947221016) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 7822347324439237607470) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 8707709954294892953608) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801155093) (lf 1008900880973979692) (lf 1044926379994775590) (lf 46732801155093)) (node (lf 11289920812058490978322) (lf 94561490010140) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023635) (lf 9372062994310682837068) (lf 2023635) (lf 2023635)) (node (lf 1040507) (lf 765688906225369100) (lf 1040507) (lf 1040507))) (node (node (lf 10551960982613777399830) (lf 6715299469142098378768) (lf 1062952873400696880) (lf 10551960982613777399830)) (node (lf 16845873323) (lf 8264916051025648255006) (lf 16845873323) (lf 16845873323)) (node (lf 15101305045) (lf 950362886474530852) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 6936723447322287325198) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 9002866869972572291086) (lf 1204357)) (node (lf 15100813465) (lf 6198817656675055681552) (lf 8707908135768241799218) (lf 15100813465)) (node (lf 34638307647519) (lf 9150404802561591132190) (lf 34638307647519) (lf 34638307647519)) (node (lf 843877) (lf 122606955462698) (lf 843877) (lf 843877))) (node (node (lf 92919001391241) (lf 3211625) (lf 747687708834709540) (lf 92919001391241)) (node (lf 92919941079177) (lf 711652306021744664) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877828) (lf 8264925065921484406828) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712016101) (lf 738665108900970504) (lf 16712016101) (lf 16712016101))) (node (node (lf 113810124955783) (lf 4496719900) (lf 6936741473815424745508) (lf 113810124955783)) (node (lf 26941189316623) (lf 7527172385566955733016) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 1117005965339246644) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 666609713886167052) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 136350381572148) (lf 846770192460939306) (lf 10671546503)) (node (lf 33538661720085) (lf 113254932578332) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272277) (lf 1004406080123928584) (lf 15101272277) (lf 15101272277)) (node (lf 1148555359906676926) (lf 6936777489418304241676) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2483101701) (lf 3277117) (lf 738671708118220820) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 7600815242275805528080) (lf 8707746011679214305340) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 9371900839435329765406) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 122608297689136) (lf 1990819) (lf 1990819))) (node (node (lf 10403029131) (lf 3375485) (lf 1062940782262845478) (lf 10403029131)) (node (lf 11611234443) (lf 711652307498156056) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 9371846803936382615596) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 6567806576947399835656) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 918841536971112478) (lf 7010564478907416199204) (lf 26939175837705)) (node (lf 96218744414351) (lf 9150539907251877609496) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 9371873831031705026614) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 855771899526365196) (lf 2023543) (lf 2023543))) (node (node (lf 88520954912905) (lf 1008916280780783688) (lf 7010609518202224869418) (lf 88520954912905)) (node (lf 855784546461073558) (lf 954875276826345500) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007643) (lf 1098994316951322636) (lf 1007643) (lf 1007643)) (node (lf 3326217) (lf 8560136003903971360780) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3375437) (lf 801722100888240148) (lf 13221666949)) (node (lf 100616656707719) (lf 7822203192758487072784) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 9371729708147047514152) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 5460866824533992112136) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017453136196747268) (lf 756694357259911184) (lf 107762877497392) (lf 81000834017453136196747268)) (node (lf 59926403964941) (lf 9371702677753190219800) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827885064449117683724) (lf 918829986595897390) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906480301) (lf 8707664918298619166728) (lf 15906480301) (lf 15906480301))) (node (node (lf 87970662170760) (lf 1008898686447255592) (lf 8707709969688055742500) (lf 87970662170760)) (node (lf 26941189333009) (lf 1144001175226662940) (lf 26941189333009) (lf 26941189333009)) (node (lf 974937) (lf 9371900862525073948744) (lf 974937) (lf 974937)) (node (lf 8121131065) (lf 8560027917512914272268) (lf 8121131065) (lf 8121131065))) (node (node (lf 1302683) (lf 1117009268907638868) (lf 1062947375842476080) (lf 1302683)) (node (lf 11511308765289750364184) (lf 6715371534432717832222) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9224371956932425629850) (lf 122607493185586) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 765699907113009166) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3539285) (lf 855765297222058004) (lf 22541666230281)) (node (lf 26940786663433) (lf 9150404794865009737744) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 9150503887250951602216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 639585919246123016) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603766799) (lf 878297595049787416) (lf 1098986071956291652) (lf 25840603766799)) (node (lf 130303739125901) (lf 7822203197156533583896) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097415308) (lf 9371900848231422787630) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203773485231) (lf 882780299124572168) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83572884127876) (lf 1144008874291871788) (lf 855775192826708006) (lf 83572884127876)) (node (lf 33538930286643) (lf 954857684640038940) (lf 33538930286643) (lf 33538930286643)) (node (lf 1826967) (lf 9372062995410194464846) (lf 1826967) (lf 1826967)) (node (lf 2056435) (lf 765688907835981836) (lf 2056435) (lf 2056435))) (node (node (lf 105014166282383) (lf 8264825971336519286800) (lf 1098982770468175920) (lf 105014166282383)) (node (lf 12013887643) (lf 7527055295275178770462) (lf 12013887643) (lf 12013887643)) (node (lf 794719) (lf 1062965521542905892) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 765690007347609614) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 87970862727188) (lf 1204359)) (node (lf 319523) (lf 6715326490739862650896) (lf 103359462211640) (lf 319523)) (node (lf 1432213954964668462) (lf 8265042151815214858270) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1892581) (lf 950367284923760682) (lf 1892581) (lf 1892581))) (node (node (lf 6198790635083801870468) (lf 3178861) (lf 90170691354660) (lf 6198790635083801870468)) (node (lf 92919873962120) (lf 83566373601304) (lf 92919873962120) (lf 92919873962120)) (node (lf 128106595147973) (lf 918828887084269612) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016073) (lf 738665111048454152) (lf 16712016073) (lf 16712016073))) (node (node (lf 7600770206283894702214) (lf 109964249595932) (lf 8707628904894762926116) (lf 7600770206283894702214)) (node (lf 61026184060943) (lf 9150485864056349065240) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412305) (lf 1144030862041055284) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121131093) (lf 7010429357724455305228) (lf 8121131093) (lf 8121131093))) (node (node (lf 1253401) (lf 918841538581725238) (lf 1044928579018031146) (lf 1253401)) (node (lf 93091568025198314593337364) (lf 900819985864507420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101272265) (lf 1044957718224109576) (lf 15101272265) (lf 15101272265)) (node (lf 8523817057) (lf 8707664920497642422284) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 4630618117) (lf 3326271) (lf 747678905762365460) (lf 4630618117)) (node (lf 1026915284316102818) (lf 9371702673355143708688) (lf 1098981670956695612) (lf 1026915284316102818)) (node (lf 17114325167) (lf 6420241649148895789096) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1062972119552196658) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3473789) (lf 846770199171924010) (lf 11476787339)) (node (lf 15771984011) (lf 7822131139562495524888) (lf 15771984011) (lf 15771984011)) (node (lf 15772278987) (lf 9371864818334892130348) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 801715503818473480) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035244958226898321416) (lf 1008913529518686238) (lf 8781451909986754379812) (lf 10035244958226898321416)) (node (lf 131403384971407) (lf 9372062965723380514840) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726246480931749908) (lf 9150593966940080570422) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114800375) (lf 1062937482385784844) (lf 17114800375) (lf 17114800375))) (node (node (lf 720660063086346376) (lf 927853686511222860) (lf 8707709972986590625834) (lf 720660063086346376)) (node (lf 1107989974220062870) (lf 954876376337989660) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810635) (lf 122605076348942) (lf 1810635) (lf 1810635)) (node (lf 3293455) (lf 855760900383555596) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 882786895388868628) (lf 2617319431)) (node (lf 127005875298439) (lf 819734300642934800) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 1116985074618105896) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 6272523563778688778248) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 900827137522073616) (lf 130852622024752) (lf 95117487743109)) (node (lf 33538393350157) (lf 7379472332187444281368) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886871749) (lf 1116988373152989230) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503584176538450182190) (lf 74772159856648) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10403094675) (lf 1144006675268616232) (lf 1098968476817162276) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 819747494782369820) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 974871) (lf 8265069198701746569292) (lf 974871) (lf 974871)) (node (lf 136905775554793) (lf 6272640659568023879692) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10478020865789331144716) (lf 1144050655733727352) (lf 5369167920) (lf 10478020865789331144716)) (node (lf 12819341491) (lf 8264898036627138740254) (lf 12819341491) (lf 12819341491)) (node (lf 794717) (lf 950352990869733412) (lf 794717) (lf 794717)) (node (lf 3522845) (lf 1071944681774759950) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79790579942186610048679940) (lf 3539287) (lf 1071938082557067284) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 9150485859658302554128) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 9371873823335123632168) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 666607514862911496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81605370723237347941498886) (lf 927848735823216664) (lf 6272640672762163413028) (lf 81605370723237347941498886)) (node (lf 130304812884109) (lf 900803493190074392) (lf 130304812884109) (lf 130304812884109)) (node (lf 100948774286038799349235726) (lf 918834384642424884) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15973843176) (lf 1098953083654373384) (lf 15973843176) (lf 15973843176))) (node (node (lf 116558434312324) (lf 878301994572759086) (lf 1098969576328593446) (lf 116558434312324)) (node (lf 33538661834789) (lf 95661001654300) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798002143725928598) (lf 9372063005305799114848) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 958573) (lf 9002776796880513089548) (lf 958573) (lf 958573))) (node (node (lf 8191210140627843104918) (lf 756683904920027152) (lf 1099009158747635760) (lf 8191210140627843104918)) (node (lf 1126004373065187482) (lf 9371729702649489375262) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1843423) (lf 950352991003951142) (lf 1843423) (lf 1843423)) (node (lf 3260711) (lf 6936777490517815869454) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 1098966279941685268) (lf 1335435)) (node (lf 1368227) (lf 8264852992934283558928) (lf 1098981670956531768) (lf 1368227)) (node (lf 1564831) (lf 7822338308443889827870) (lf 1564831) (lf 1564831)) (node (lf 1876131) (lf 1062972119015325738) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793767399558) (lf 3285391) (lf 1044925284241702948) (lf 7379454317793767399558)) (node (lf 127554691563656) (lf 927825091356753944) (lf 127554691563656) (lf 127554691563656)) (node (lf 128107668906121) (lf 1144008871808237612) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150634525732254580904) (lf 747672308155727880) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7600842271574514024582) (lf 116561319460892) (lf 846766893926055972) (lf 7600842271574514024582)) (node (lf 34637770743823) (lf 8265060162915189489688) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750363153) (lf 7527172402059630149686) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905641320661) (lf 8781316788803793485836) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10330573011789929414664) (lf 1116992774085738550) (lf 6936777505910978658346) (lf 10330573011789929414664)) (node (lf 34638441930803) (lf 1116992771199516700) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564270233) (lf 1004392886252634124) (lf 14564270233) (lf 14564270233)) (node (lf 3252619) (lf 882782497342423052) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 765693304271880212) (lf 9463472261)) (node (lf 1368103) (lf 7527046280379342618640) (lf 1368103) (lf 1368103)) (node (lf 12819341473) (lf 8264916056523206393896) (lf 12819341473) (lf 12819341473)) (node (lf 7852630117) (lf 122608297689144) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3383707) (lf 1044928582776586282) (lf 1155085)) (node (lf 33538393350187) (lf 6346436649659320827928) (lf 33538393350187) (lf 33538393350187)) (node (lf 1679437) (lf 8265096202707324796972) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 882780298319101960) (lf 7315693645) (lf 7315693645))) (node (node (lf 10035389090457605734408) (lf 878296496611885096) (lf 90165322645540) (lf 10035389090457605734408)) (node (lf 131404458745999) (lf 86864908501020) (lf 131404458745999) (lf 131404458745999)) (node (lf 134705007206549) (lf 8265060189303468556360) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880247) (lf 6272631652368769122316) (lf 16577880247) (lf 16577880247))) (node (node (lf 972865490711134344) (lf 1144026468625399884) (lf 9002866885365735079978) (lf 972865490711134344)) (node (lf 31339772715033) (lf 1008922871206674460) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056415) (lf 950352989795991572) (lf 2056415) (lf 2056415)) (node (lf 3490065) (lf 9003056020057410568204) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 1098959680723877908) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 954842291477315600) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747322053) (lf 8264961092519480180776) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 6936606350433440595976) (lf 7449944167) (lf 7449944167))) (node (node (lf 774698310208405636) (lf 1116999919636250640) (lf 129753110380600) (lf 774698310208405636)) (node (lf 59927477723173) (lf 8264916047727113371672) (lf 59927477723173) (lf 59927477723173)) (node (lf 121509793800333) (lf 7822338317239982850094) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943823) (lf 7010609499510527197192) (lf 16040943823) (lf 16040943823))) (node (node (lf 46730922074131) (lf 918828892922937388) (lf 6936741474914936373286) (lf 46730922074131)) (node (lf 1466419) (lf 1008898681950502940) (lf 1466419) (lf 1466419)) (node (lf 1777863) (lf 9150539935839179931724) (lf 1777863) (lf 1777863)) (node (lf 136905708437720) (lf 6936723446222775697420) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 85837127663780156267462668) (lf 6198790635077291409424) (lf 855787287454646320) (lf 85837127663780156267462668)) (node (lf 12685041835) (lf 6715389548831227346974) (lf 12685041835) (lf 12685041835)) (node (lf 6241820701) (lf 950357388916310052) (lf 6241820701) (lf 6241820701)) (node (lf 3473695) (lf 738668407972724750) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79791760605869320014209030) (lf 3318163) (lf 9002857866071852417044) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 9371864802941729341456) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893165191) (lf 9150593959243499175976) (lf 13893165191) (lf 13893165191)) (node (lf 13282128667113555558440) (lf 8707529810309797806088) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87420906365063) (lf 1144003925751349272) (lf 6936723459416915230756) (lf 87420906365063)) (node (lf 1062952877763674252) (lf 1008889885857579032) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 131405532717199) (lf 1008916274136809524) (lf 131405532717199) (lf 131405532717199)) (node (lf 1949928) (lf 6936615359831718608908) (lf 1949928) (lf 1949928))) (node (node (lf 3691192343) (lf 1116999921649516590) (lf 8560136018197622521894) (lf 3691192343)) (node (lf 64324987412517) (lf 927837185984806940) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901717) (lf 1004384089891045384) (lf 8120901717) (lf 8120901717)) (node (lf 14020074998952721350716) (lf 855760899175481356) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 88521357598865) (lf 819734300642738192) (lf 1062947375842525234) (lf 88521357598865)) (node (lf 1548349) (lf 927828389891833886) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 846767994981285926) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 855761998687174670) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 8781496933888400261134) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 1008885487810871312) (lf 8560172053591711318066) (lf 15100813471)) (node (lf 1423171020843745308) (lf 7379517371482252951582) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 1013431976714764448) (lf 122606955397162) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 110511187370119) (lf 3514795) (lf 8707908119275567382548) (lf 110511187370119)) (node (lf 57727649128457) (lf 9150593946049359642640) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120437257) (lf 7527055302971760164908) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 1062937482117349384) (lf 15638257865) (lf 15638257865))) (node (node (lf 113811198713999) (lf 107213926793244) (lf 765702099828031524) (lf 113811198713999)) (node (lf 26941189349391) (lf 7822239225953552613400) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071978770998018190) (lf 1117004865827602484) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846332147) (lf 6051198665889813790732) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282175639) (lf 116561319460916) (lf 1071947978161913894) (lf 12282175639)) (node (lf 31339638464533) (lf 100059182432284) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901705) (lf 74772361183240) (lf 8120901705) (lf 8120901705)) (node (lf 140204310388927) (lf 1071933684510490636) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1089541) (lf 3277113) (lf 738671706507608084) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 756683905725431824) (lf 8781505966376422457404) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 9150512888952648220702) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 14965735472) (lf 1925315) (lf 1925315))) (node (node (lf 5033271307) (lf 3449251) (lf 91270202982438) (lf 5033271307)) (node (lf 10994736873683535806474) (lf 6198817661073102192664) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1044953874296258696) (lf 7822320301741961707564) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040960235) (lf 747672310303211528) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854089) (lf 139651063988252) (lf 1098968476816900132) (lf 26939175854089)) (node (lf 91277957943850287122169870) (lf 9150512885654113337368) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1990867) (lf 9371864823832450269238) (lf 1990867) (lf 1990867)) (node (lf 1117027414004498644) (lf 801728703997820940) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 88520954929301) (lf 927851487487967304) (lf 846770192461004842) (lf 88520954929301)) (node (lf 93696104730989123407855638) (lf 1117002666804314140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680011) (lf 950362884863918092) (lf 680011) (lf 680011)) (node (lf 3211529) (lf 1098955282677432332) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3408201) (lf 8707628896098669903892) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 783705503489703952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1556640) (lf 7822203205952626606120) (lf 1556640) (lf 1556640)) (node (lf 6778560549) (lf 116011093852220) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217805837) (lf 3539327) (lf 10737877040) (lf 42334217805837)) (node (lf 59926403964965) (lf 7822176175558769311768) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 9372062976718496792620) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 7231925392399170682888) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 720655664502898824) (lf 900812295390167080) (lf 7231970443788607258660) (lf 720655664502898824)) (node (lf 1071961176664227982) (lf 954849988058529820) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9002984002601856041108) (lf 9371873840927309676616) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 7010501415318493364236) (lf 2039929) (lf 2039929))) (node (node (lf 1946378251) (lf 1008922875703066708) (lf 846774590507466800) (lf 1946378251)) (node (lf 66524279021593) (lf 1144050653250650140) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056395) (lf 116009886548010) (lf 2056395) (lf 2056395)) (node (lf 3490073) (lf 6936642382528994508814) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 3424597) (lf 8707664924895688933396) (lf 11208417415)) (node (lf 22542605918217) (lf 7527091316375616405520) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 9371846801737359360040) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 6051171642093026263048) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891648401540) (lf 878288798956634136) (lf 104464342712382) (lf 918828891648401540)) (node (lf 130303739125925) (lf 7379481339386699038744) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062962225558880396) (lf 9150512897748741242926) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718415) (lf 8781496930589865377800) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801187861) (lf 1008913530458210348) (lf 1062940778772693030) (lf 46732801187861)) (node (lf 12282388627) (lf 819749693805658140) (lf 12282388627) (lf 12282388627)) (node (lf 1728663) (lf 8265096221399022469198) (lf 1728663) (lf 1728663)) (node (lf 17114816755) (lf 6936741460621285212172) (lf 17114816755) (lf 17114816755))) (node (node (lf 10551960982613777399822) (lf 7379382255796850196496) (lf 1071960072789655600) (lf 10551960982613777399822)) (node (lf 12819259563) (lf 9150359766565317345310) (lf 12819259563) (lf 12819259563)) (node (lf 15101305037) (lf 1004406082002976804) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 7010510423617259749390) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 738678309751390228) (lf 1335429)) (node (lf 15100813457) (lf 6346391609265000529936) (lf 8781713126461723738162) (lf 15100813457)) (node (lf 69823216672815) (lf 9371765731446508404766) (lf 69823216672815) (lf 69823216672815)) (node (lf 876645) (lf 950362886877184042) (lf 876645) (lf 876645))) (node (node (lf 110511187435657) (lf 3228009) (lf 765702107344224292) (lf 110511187435657)) (node (lf 128104447402149) (lf 756688302966538264) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135164195684672269221896) (lf 9150368781461153497132) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241481) (lf 6567779555349635563528) (lf 15638241481) (lf 15638241481))) (node (node (lf 113811198697607) (lf 13086654492) (lf 7010528450110397169700) (lf 113811198697607)) (node (lf 61026184060967) (lf 7600959361861928157208) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523155985) (lf 1144027563506122804) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315699) (lf 6567707499954620760076) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282224791) (lf 136352529055796) (lf 855777391849898026) (lf 12282224791)) (node (lf 64325524299813) (lf 123151745187868) (lf 64325524299813) (lf 64325524299813)) (node (lf 14564368585) (lf 116007604191240) (lf 14564368585) (lf 14564368585)) (node (lf 1148553160883421374) (lf 7010564465713276665868) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4630585349) (lf 3162431) (lf 8707601874500905631764) (lf 4630585349)) (node (lf 125905692598437) (lf 7822176171160722800656) (lf 8781532987974186729532) (lf 125905692598437)) (node (lf 12819292319) (lf 9150593953745941037086) (lf 12819292319) (lf 12819292319)) (node (lf 1597603) (lf 127558314950704) (lf 1597603) (lf 1597603))) (node (node (lf 11476770955) (lf 3391869) (lf 1071947981517602854) (lf 11476770955)) (node (lf 15772000427) (lf 7379409281792660979736) (lf 15772000427) (lf 15772000427)) (node (lf 13893214411) (lf 7822338316140471222316) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 6936741458422261956616) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361882121) (lf 927848736225869854) (lf 7231925407792333471780) (lf 44531361882121)) (node (lf 131403384971431) (lf 9371900836136794882072) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762974726248130400632900) (lf 8265096208204882935862) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 882793497290637324) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307817394325) (lf 1117002671837872200) (lf 7231970447087142141994) (lf 119307817394325)) (node (lf 1107989974220161190) (lf 1008918473160097820) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608356753915930) (lf 1099000914021089292) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195149) (lf 8707709956493916209164) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 81367618945044) (lf 13221798021)) (node (lf 127005875314855) (lf 8264925050528321617936) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 927833887449972776) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 720652915320127496) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743115) (lf 878294295977984016) (lf 10738073648) (lf 95117487743115)) (node (lf 33538393350181) (lf 6420241640352802766872) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947084) (lf 927837185984856110) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1067481769849749676) (lf 8781451894593591590920) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 87970662154376) (lf 1008913530189774888) (lf 8781496945983028166692) (lf 87970662154376)) (node (lf 26941055115281) (lf 774711497837576220) (lf 26941055115281) (lf 26941055115281)) (node (lf 729111) (lf 9150593976835685220424) (lf 729111) (lf 729111)) (node (lf 66528306077753) (lf 8707601870102859120652) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269907) (lf 1144030866671910996) (lf 1098976173398310960) (lf 1269907)) (node (lf 94300641405253634983526424) (lf 7379454321087469649950) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1810525) (lf 10738098232) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 87970460073998) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133852274697) (lf 3359063) (lf 882786895388934164) (lf 40133852274697)) (node (lf 57727649128487) (lf 9371765723749927010320) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172895966150788) (lf 9371864816135868874792) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 720657313366704136) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789811215) (lf 107212584681496) (lf 127554087092304) (lf 43432789811215)) (node (lf 103915460010125) (lf 9150368770466037219352) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 9150593962542034059310) (lf 1695823) (lf 1695823)) (node (lf 140203773452463) (lf 1044909887320621064) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954846693886673028) (lf 1144021519279570988) (lf 91264834273318) (lf 954846693886673028)) (node (lf 31339638579237) (lf 1008900880973791260) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023623) (lf 9150593983432754987092) (lf 2023623) (lf 2023623)) (node (lf 2056427) (lf 8560054939110678544396) (lf 2056427) (lf 2056427))) (node (node (lf 105014032031887) (lf 9150269686876188377104) (lf 1062957271447273520) (lf 105014032031887)) (node (lf 16845791403) (lf 7822203200455068467230) (lf 16845791403) (lf 16845791403)) (node (lf 778319) (lf 1062972118612672548) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 78069084061710) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 801728704534691860) (lf 1335431)) (node (lf 352291) (lf 7379409277394614468624) (lf 1044938474622779448) (lf 352291)) (node (lf 1432213954964668446) (lf 9150485867354883948574) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 1925349) (lf 116009885892650) (lf 1925349) (lf 1925349))) (node (node (lf 7379382255801213173892) (lf 3195245) (lf 846766900637040676) (lf 7379382255801213173892)) (node (lf 127554691580068) (lf 819738698689249304) (lf 127554691580068) (lf 127554691580068)) (node (lf 128106595147913) (lf 954857684640104492) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016041) (lf 8560027915313891016712) (lf 16712016041) (lf 16712016041))) (node (node (lf 7600842263877932630150) (lf 112163272884252) (lf 9002776810074652622884) (lf 7600842263877932630150)) (node (lf 34637770743847) (lf 9371846792941266337816) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750395977) (lf 1117015860944044084) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121131061) (lf 7231790286609372577804) (lf 8121131061) (lf 8121131061))) (node (node (lf 31337759301653) (lf 927848737836482614) (lf 1062942977795948586) (lf 31337759301653)) (node (lf 93091568025196665124454420) (lf 918834384642424860) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711950553) (lf 1004380791624548364) (lf 16711950553) (lf 16711950553)) (node (lf 991329) (lf 9002812825677532119052) (lf 991329) (lf 991329)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 6936723450620822208532) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 774698304234946576) (lf 8781695117560772362300) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 6715389554328785485864) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 1098994319501459506) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3506557) (lf 855777398426681386) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 8264852997332330070040) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893197963) (lf 8265069181109560524844) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 74770549178376) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389073414974177288) (lf 1116999920575774750) (lf 9002812838871671652388) (lf 10035389073414974177288)) (node (lf 105015105872015) (lf 756691601501437980) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704738771141) (lf 9371954895824997842998) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130791) (lf 1071944681640542220) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969714099905612644488) (lf 954875284275494988) (lf 8781496949281563050026) (lf 7969714099905612644488)) (node (lf 31339772813353) (lf 1008919572671741980) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056413) (lf 122605076414478) (lf 2056413) (lf 2056413)) (node (lf 3375377) (lf 8707718963693170966540) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617368583) (lf 3408207) (lf 1044916484390125588) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 900799095143563280) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681079912863791333380) (lf 1144006672784982056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 630578717843881992) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787525) (lf 918841536031588368) (lf 134151156957232) (lf 112709673787525)) (node (lf 59927477755949) (lf 7527046284777389129752) (lf 59927477755949) (lf 59927477755949)) (node (lf 112713566560397) (lf 1144009971319865390) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538449985582) (lf 1044909887320424456) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 12013707411) (lf 1144021519011135528) (lf 9003056033251550101540) (lf 12013707411)) (node (lf 1369121227842879504) (lf 900812289282998300) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 103367511432038938879508502) (lf 9150512914241415659596) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905641238745) (lf 747674507178983436) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10478164980977407000588) (lf 1144050657881211000) (lf 127550328602672) (lf 10478164980977407000588)) (node (lf 12819341483) (lf 9150341752166807830558) (lf 12819341483) (lf 12819341483)) (node (lf 6510321693) (lf 1004396186398179364) (lf 6510321693) (lf 6510321693)) (node (lf 3359007) (lf 6125057700878335901710) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760533807327459983364) (lf 3359067) (lf 1098959680723943444) (lf 79791760533807327459983364)) (node (lf 31339370061861) (lf 9371846788543219826704) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503794375) (lf 8265096200508301541416) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 666607515399782408) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 954870333587488792) (lf 747687701318516772) (lf 87420906365067)) (node (lf 846771849111306380) (lf 918817891967991832) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465358) (lf 1008906378532012084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15973843176) (lf 720654015100207116) (lf 15973843176) (lf 15973843176))) (node (node (lf 1237015) (lf 900827139535339566) (lf 7010609516003201613862) (lf 1237015)) (node (lf 33538661834773) (lf 819750793317302300) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777753) (lf 639585919447449608) (lf 1777753) (lf 1777753)) (node (lf 958525) (lf 801717702841729036) (lf 958525) (lf 958525))) (node (node (lf 8191210140627843104910) (lf 774698303697944592) (lf 846774590507515954) (lf 8191210140627843104910)) (node (lf 1126004373065121946) (lf 819741997224329246) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1827023) (lf 116009617195046) (lf 1827023) (lf 1827023)) (node (lf 3309863) (lf 8560090969007209201678) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597579) (lf 3506487) (lf 6125057704176870785044) (lf 1597579)) (node (lf 1400995) (lf 9150296708473952649232) (lf 1062953972912341048) (lf 1400995)) (node (lf 2089151) (lf 9150503881753393463326) (lf 2089151) (lf 2089151)) (node (lf 1925351) (lf 1071972721200316458) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399556) (lf 3342703) (lf 1062939682751217700) (lf 7379454317793767399556)) (node (lf 1400875) (lf 954846689523630104) (lf 1400875) (lf 1400875)) (node (lf 1044953874296258756) (lf 7822239236948668891180) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1925227) (lf 747672308692598792) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 123156241842204) (lf 855774093315014692) (lf 1187857)) (node (lf 61027123585067) (lf 9150503878454858579992) (lf 61027123585067) (lf 61027123585067)) (node (lf 12396576851988690042896) (lf 7822320307239519846454) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136905641205973) (lf 9002677717688710758412) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573028832560988180) (lf 1116999922186387510) (lf 7231925411090868355114) (lf 10330573028832560988180)) (node (lf 31339772796967) (lf 1144014369366392860) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711884953) (lf 950352989259120652) (lf 16711884953) (lf 16711884953)) (node (lf 3293443) (lf 76971183112204) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 6936741465019331723284) (lf 10000343173)) (node (lf 30239724216359) (lf 7822194185559232315408) (lf 30239724216359) (lf 30239724216359)) (node (lf 12752224416) (lf 9150359772062875484200) (lf 12752224416) (lf 12752224416)) (node (lf 7315693637) (lf 127558314950712) (lf 7315693637) (lf 7315693637))) (node (node (lf 15944059559941) (lf 3408255) (lf 1062942981286101034) (lf 15944059559941)) (node (lf 26941055131661) (lf 6420223625954293252120) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 9150539918246993887276) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 74772159791112) (lf 7315497005) (lf 7315497005))) (node (node (lf 79724190736521) (lf 783718705078321192) (lf 1044925280483213348) (lf 79724190736521)) (node (lf 855780147877691534) (lf 819741997224149020) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470204565) (lf 9150503904843137646664) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 738667307924226060) (lf 17114783975) (lf 17114783975))) (node (node (lf 972865490711117960) (lf 954876383787122766) (lf 8707908131370195288106) (lf 972865490711117960)) (node (lf 66524279136297) (lf 1117009263874179100) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826971) (lf 1004410478975811604) (lf 1826971) (lf 1826971)) (node (lf 3522833) (lf 9003074034455920082956) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3211601) (lf 801722101290909716) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 1008885487811067920) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 9150404808059149271080) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 7010393326728413020168) (lf 7047274535) (lf 7047274535))) (node (node (lf 918813498284261508) (lf 1144003925214478352) (lf 134151156957240) (lf 918813498284261508)) (node (lf 59926403915789) (lf 9150359763266782461976) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 8265060175009817395246) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 7231970428395444469768) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190509587) (lf 918841537910636588) (lf 91263223595046) (lf 46731190509587)) (node (lf 11289650596080848748562) (lf 1116985074618007580) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 2023641) (lf 9371900864724097204300) (lf 2023641) (lf 2023641)) (node (lf 1121531563521933528) (lf 8560036924712169029644) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10478164998020038557708) (lf 6346364587667236257808) (lf 882808885621522480) (lf 10478164998020038557708)) (node (lf 12685041819) (lf 7379472335485979164702) (lf 12685041819) (lf 12685041819)) (node (lf 761933) (lf 1004400584444756004) (lf 761933) (lf 761933)) (node (lf 3490079) (lf 6936714440123032567822) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605869320014209028) (lf 3375457) (lf 9002866873271107174420) (lf 79791760605869320014209028)) (node (lf 57728185999397) (lf 7822347307946563190800) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486430125394151096454) (lf 9371954888128416448552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 765699906710355976) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 96216999387271) (lf 1144021517937393688) (lf 747687703466000420) (lf 96216999387271)) (node (lf 1062952877763625100) (lf 1116976278525083672) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 131405532684431) (lf 1117002666804314164) (lf 131405532684431) (lf 131405532684431)) (node (lf 1933544) (lf 7010402336126691033100) (lf 1933544) (lf 1933544))) (node (node (lf 3691241495) (lf 1144021519413788718) (lf 8707709970787567370278) (lf 3691241495)) (node (lf 64324987412501) (lf 954858784151683100) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385241) (lf 1004392885984198664) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 882782497342357516) (lf 2089087) (lf 2089087))) (node (node (lf 10805829785) (lf 900799095143366672) (lf 1098976173398360114) (lf 10805829785)) (node (lf 33538661785629) (lf 954849988058710046) (lf 33538661785629) (lf 33538661785629)) (node (lf 12986944728738600517712) (lf 950362886608748582) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195179) (lf 7231970431693979353102) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p35501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ac405489b87de20a4172865905ce086c11c8e611de20334027804b1dda139c73d84c703a62e2a414c6590f67086c11a43ef8cb2086c11a865904360fbc3d982fd008e08e23d9ceb307de3bc435183ed042e0bbc51e8e611dda0294263863f0f434a4c15243ed9d663afc93f830707da018c73643ef85e639841788ee11d66085c32c80cd043608e4004804b1cf620a41f6ceb31d7e086c180927f0612096c3378ef2819b03343d942ad851e1bfa12ac8a90fdd033610b82191d663b240668ed50f4208bc1718ee107060e1473d8ef50e120ab415783e707de0fb412a47a19daa086476482171d66086c94c8e7b009608ec32c8ef507ba0e1477040cd842e3acc10d87a1019a195417382348f43086476482171d66086c15c92c904650336066889b0f423bd23d9cebf04364af43d982b9046a08cc32a80471de20b6473047b3a57a086c3d98655046a08e4178804b1dc24b2c73d47b3a57a033477a889b0f423acc3d98ef10c7a28f477692bf1cc20bbc3bd8ee0a57f02942639293054d28f610d804f0cb608e244dc0cd1dea086c119804b258e39ea3d9c0cd1dea3bc475f821b0d3e1a843518ef31d661e8495082331dda002c02382b71cc2139c19a84c714791e8617192d0819b3bc410d8659046a08e40138047009e012c7308eed1cf6033435192be819b3bc431f84c708961b0444c889b0f3a1e8441f87b308b6059c06680a5257f4b3475952bd9d7e098495e8ec925c63b5496e92bf1d660ae495d92c48fe71e743f9495d843608ec32d8eed0caa3bc475f8e6109ce131c4ae8a3ca5cb0ae475f821b001602bc11d8e610caa0b6477852e3a57a3b2497182b91daa4afe10d837106e639ec95f8ef4a5c74af4764821b25c63acc93f828f1daa3bbc1b6837106e63b8473d8ef50096196411d82ef05e2398477880a50c6a1a8c15387fd0f36225436084bd098e49d477652e39daa4b7610d836d06e20dcc7708e7b1dea0b8c95fc04b0cb208ea336c44f00ca13fc336847ea57b3afc10d92bf1cf6012c95e92430476186432a8659247e3bc477a929b25ba0c0496a82b707ce02d477583111cd94a6e16082d725363aca96ec26106a620243cd87fd25a63acc1ee92d1a5a23b82969c6a305454af676a92d31d660ae495f8e7b04c23afc10d92dd247e1c2477a83851dc20bbc1ea8e611dd6029495e52e18d524b7e35585cca5bb4b4c75992d5258a1ff43cd880905724b6e13083531d7d4b1615c92c51d7d4b567598ebf24fe0c141d58eeaa5a74afc73d82e31dc208bc1f383ef07da0ab415792d50e124b4a96cc35325af1fbc4548808a5ab3b8412a92d39dea4b461c28ed484ab086c91f81570096363c6c9825508a2173429e817284ab18c401282550c6200943a192cf83220ed295fd2bf25323aca966c2e31dc24b2e1c18ed4a593011c7308ebf05aa4a6a963c38b1da94b0e10d86590e1208ec006836aa57f4afc9618ed4a58b4b041518e610d460bcc77852c3845e0ae414f826107060e2c7708ef505de0bc43848e611de2029435182a70ffa1e6c404888b112a4b0c1478eef0c6a1b0425e84c70e463bb43a392af09021a02961c2611d7e49fc1a952bf9daa0e0c1c58ee1257e3bd2960c0a5057e0a8295fc2611d7e086c32c823b008e39841ea80a5057e3bac95ec30505424aee3fe879b257320241a952b78fe21ffe45587fea56b05441af48138486204c1af482983a60294164840705424aac41452b38f3620441af52b1879620444548820a55f1134027865b08d54ab6226804f0cb611b2955c8a90ff9204e3f888ab10254aa694792a78fde1e6c445867aa54b004c15b44ed8ac20ed2273c4ed0b6a139a951c8a3107d4a8610d804f0cb608da94fc899253b228c3f35299a5323b5294dc3dd1dc14a661c183711dc20f74764495d816a19dc4ae823b0c2e195415b83350df14a5e186830f1cda3bcc05a92958d660ada949c6c10ffa22a444a4a3d9cc239b40a4812314794a462f2858d0c094a3e10b805706320912946c7b7251722f43eb411b8aae1f6c453887082330464009811aa5131c24393528794c21c6c5414eb194c22bfc0378cfe9d47015432f82449d373a8c74d8eab06163ac2751d2871d460c1474e5287862e0c0c75d52858cde4a0e35386f0a50317d43c485c70a01212e450884aa4ff3a9c75f83031d65498e2fa85970c0d497e2fa9262893317dc92f4495893212542ba46b58d6a0ada385c5750b9a1c2c31887690e8949f61fc927b8ede1db43185279a49607ec93bc1cb004912a623b847904bd128e254855d094549d6226853f0cae11ba559c30101da2aca357c6b10d5e1732939c59d03752ace55580f1156549c62ce81bc8d0722c443246818d061834340526f8bba14c4936c1d724d7219c45387cea4d3175c0eb85ff24cf1f344588880899712b4265525d8b2a17d492e85b50c0549962fb847524c712bc281526185560d1292fc4750a0d497623a85f50a05496e3b5878ca4b317d492bc5e70c05495625784e2a4a73a7475b82731d8149460d1924f8fae22f43e0524d8b3e06f242fc7df110e23120dfc6b70b9906d60df856103690fce41e88ab10bd0fc61f985cb07e1492e0c481c903f5492619d825ea48f07340fa524581261292058c17f03c902b605680b10b99490e31486172483012c11d523f82ae0daa91ec2130455) (ReplayFast.packedGroup 6 0xaec75982cf1dc21ab41f182d11cc20f9495d84958c921b3a237c04501c90fb644387c684530fb475f8301019a3a5476a8277111e08a21f6c0e707da3b2220bc0af01b90d4632b853f0e550bd632684950d390a8e066879d1d2908a60668e950426089c1148027007600dc01986410c8a3bb473d8e611de23bd426f927485434a4c3f240e79daa033474a8ebf04ee08840738eeb05463acc1ee8ee107020b3c15087e30fca1f9c45488ab114620bc411882b080e0bd4180830b06260c447538ef31cda19bc05a806324920e6c3f783cb0b160d443c8841686a33a147368d9103c2070c0bc811303c605043eb8e61117a074c3e0819c85eb033474a8ebf05463acc1ee8ee1059e0a843f288ab10163b5413b8352854f19a497342a39daa3afc0738eeb019a3a5413b82bb060a0a8c770888f05410a8e0738eeb1d7e0c140668e9505763b5413b82131b1e364c1f083df05460a9c3f187e5115222ac3fe880b25824b4c1a88e611de2047c95d82f501c50a8e75f80cd1d2a0aec76a82770426363c6c98387071239ec77a881308de08ac3f188a90ffa4b0496982a31cc23bc434f92bb05ea183e32886ce88df033474a8d8f1b264bb2153ced5019a3a5475f827725d50a8676a80cd1d2a3afc13b838108dd039e76a80cd1d2a3afc13b821307ce0f547598ee105760e0423787e311521ff40738ef306121a9415140e79daa033474a8ebf04ee3b841c08eb3057611bc3f188a90426039c180833905423a9a073ced5019a3a5477083811d7e3acc15d827708de1f94455888d0fc622a43fe82a70c1e18443518ef11daa033474a8ebf04ee1bcc0738eee854f3afc0668e951d660aec1108213054e0a8c054927f25aa4ba2073c7510cf5038e071800b01cd200e419889d10054bb632386411dda3bc402684d524e94bae0668e95042608a4113864510263bd2952c66f0d664a9412f52e98cde39b4973c06304bd4b96352832101520a923f7ced5019a3a541c0839b079111be0668e95042608a43f782270c823bd42378ef0a5c7044c0308574a50315742af9280905b227441652dd81520c6415252db8bca1512968c7390b361a6c3af445b8896131c22d44d78b9a02b426b80e4908321f442052c584aa1f8a95dc4d909c2173295cc157256301140b652978cca18c223cc479004928de225852d08b1223e3f2929306a5204e0668e95004e00ec01b8eed1cf614fc0ab817288df19440668e95004e00ec01b80331dda39ec730844d0a7e11ba3f7c2130c8a0e3c11442a18ffa1fbc15182a10c22000c122479d84ee3b523cdc04d0a7e05ca3b1c6c50c610fb60668e9506de3b52171c06904b903361718eb31d7e1e6c0668a370c22183c1f6828f1dde3b5440982611d7e0d4c406879d0ea2223c33d475b8eb6157c3b14c839146223a51bcebf05c63acc51b879b860a1e6c7754a3787da3afc1718eb3042e204c13092bb05451e6e06682e31d663afc10d830106120c1c7798e6d0cde018c51b423b83a2073c01240cd87da098476a8ea7019a3bac1d08ebf05c63acc10b927f0476090c3f7879b10264ae2066d29705c649fc40980cd0836320a94bc2e324fe3acc10b929725891ebe45587ae84770b8c93f823b25624a5e3fe879b10120fb4171927f10264b6a11dc61107da0b8c93f8eb3042e204c1308ebf0476011c73080a5252d08ee10d83ed0536193c11d52b185c63acc10b92c4a53720043f9928ea52f4aec15247998f32001a51bc41904bd25761968063056e187c12f42e385c6086c4ae92970c9e08ec0238a3706624a6c7754a379cc2204c0668ebf1cda05240918a36a5370fb494b828f1d4e25741808ed51026098494d8ebea52f25741f6829b065e1bf24aec2e307da086c94b8ea7051e3bbc4ae82b70d5a1acc37c495d85c6204c4ae42e385c63b8417387791de10d8610a839f06c14a6e1a992d725c5257600580af12b94a5e40980cd1d7e086c94b8c8283e307c408948139daa3afc40986551de20b5c77082c11d66185c15c821b05b2398405783d71dd64a6c76482b70cb23bd43278eef07da0984066874f25ba0e74958481385723afc10d88131dc20b5496852e3860208541d082430482198402b8ef3066a39b296ec2190e060d841ce839f1dd60cac753481385723afc10d88131de20b64968489991462262409c2b90436204c968ce61008e08ea966c0472597086c11d52c9a5ae0d62959c44d08df137c23752418896190c296845a90270ae43e48e7b07da09840668ebf04360afc75986ad04764b9496482b71d920c041eb821902a23bac92081231cda0cd41968ef31d4e19841d28812a4831f2473d815104320fb413080cd1d7e0d6476a8809073a4aca3e4c21b2481135626d84d50b990fb610d83ed057208d41f68ebf0caa3bc416c82d71cc2226c77047a3915220421f7c7a30f910fb61f68ee107de1ddc77a52c780ca15d295fc44d08dd4af60348574992b4a4c44b483b8c9e1bfa3d0c6ad0d9d0fb61f78ef5019a28f4776864310761954778889b1cc2139c2638c9505c63acc1f687a09137086c02382ef04651e863518217014a131c3d0483b87de3bd451e8eed0c86112c10d823504720b8c17782f1004e012c75983ed1cc23bc473d8217014a1a8c263852d054a116c3fe88a910750fbe10d865907de226c77082e304694a66031825aa527)) (q (ReplayFast.packedGroup 6 0x17746c753498b3e1d729a3c7610cce15d29a2c1671b1d4d0e39a875ca683059c0ec479f86fe0de40ec4007800e21f43cf533f8c9218c299ec179033d02c62f9841101614a562fc9294a67717cc20680b0a60f11d498353398b3a023c0a7814d015603940248045094215c40db47b98f9a1ee2435c88710d51efe41c87be90ab22f442a533780da01c456a4833807a03720d2c21f1065066e0d2854f03354cd620792daa65b17e499653338a9e15341d453318a4215f40b387190bba14ca2a0c5230a814cbe061850f02711e76291879ca65b1ba43c6532b8ac215cc3ae53298e6e1a143ac53278bf21cd43c553218afe4c82991d17f098a3d72929d1650512494a96dc23f0751230e19488c324af22844034c4182c6076261fc5e302c2173c97b819e987b14840b192568faf17ec0c781cd03f518ce25785cc875f10642fa8632875b0eb42b983ae897f1f5c20c8c3d0bea12fc61f86330f22310261ed2db18794b560c38593037149fe2db85b907e9495e38a8532987717ec96a46078bea181a304c5f50c1130de0448081004930d629084550a5d206e45e881a8c0f166430346ed8dda2d3a5e4c47310df22f44378556969f1cec39f86308c0717d42ca8602957b230c42dc8a110b51f5e61b8b4f24ae12fc61f87d724fe2f240bf93228faf12fc61f927f179217cc0e1817f25b630f42fa820d157a0f043c88c4118761f0445e87d70162102c2068c350dd2496a61dc4bf187e162c2fa819f02c630ec2f28602a64b01bc0d1527f897e30fc10387971879495e5a78c37097e30fc92b8bc902fe49fc991d2db187a16642c68abd263e30ea990c163033d49fe96d8c3d0c1717d43055257969e12fc61f8c3724ae49fc61e85990b1a2af461d817d263f0f0498dc5dd02c64c5e38a8eb2a4ff15842af84bf187e1e549828c40a4af17ec93f8c410856495c96dc4bf0f2e30fa960c42b0bf61dac98b878aa4ff12fc3c88c3ea4af30f430385b70b721e2c2b981f49dd717ec21b9246944749ec5114c398a4e1732511c42d07ea0fdc1b492e68a6b1ce43ae44bf9cda31042f88535169e49fc55e84bf1dd630f42fa8597041e081c3ae8a231792159439c81c3186e104405887d7117a1f2c96085e303ae030c92b8c38a583056c0b192db1875173e0b0840303b112fe93f8abd169e39b462085f10a6a4c6c5e481c31dd630f42fa85972582181c3ae8c3b0b9e179c39c852102c615fc61c8765186e104405887d70fb222f445887cb10c621e40eb84bf0a614c76037819ca63714d47758c3d0b2e4c5c3ae42358c9e08d298ac5fb262949fe2cf8e6d188214d43ae856b0f2649fc61e53198b0214742ff53178ad615cc98ac41d248d4c4e29192da8fc320e43f053118bce1812987c7db074e2076453881ca61b220c3e2c8a70f894c2e38d8eb2a6131cdc3998630a60f1b9c28053058bf210ac0fa85cb0f154b4e96987d6a6071da43b38630a60301140b6801b01c94bfe19091e68a8b148c2f48544a5fb148c2a2454188ba150297dc5230a814be60ec92f78f9a1f0a97ac1c302f220440f2409fa49e067a04ec09d0012027a415c68d10551bbe37686ef0c6114d629a8e6d18814bce0b18d8f8a42363a978c7610c961ca2977c6db0dc218c2975c59f03714b4e45e887ea52717ec211818f03e9208e2cf88229d6715fc2908eb28a6b14d45a74eef8e7221962cd86950ec120ce35682b68a6b4bac5e48eef187614842f888330e2617740e188650f2630f42fa85972526181c3b285e71872110c2058419186e02c43eb87d9117a22c43e5886310f2075c29a84bf897e16ba45dc8bd117521969758bc91dde30ec389886490cf1a5437f48658be24b4c0e185dd0a4217d41079293041a288c55e857f02f214cc43288671162229c3ec87c30f9e078c0ce92ed8242075a975d2eb040e4b4a975c83325d310742214eef9dde179496952e7856618c2777ceef25a54b56217818f248d3bbe2fa85910c0520ce7778c3b106630f42c885e5127b17d430148339dde30ec38f871d0b2220ca49dc6950df920ce49d893d0f2620cc62052d38f2630f2960c5910bca181a94ac4310c6520ce39a8832a52311d425348af916222ba777c3fd0e263bbc7758c3d0b2e4a445e482070c154a465a792930b2e177429081c3111e14cc2bf9290a527165c0b19291957a49fe106860aa4eb124c77ac8651de722c4423482f8b3e20ba778c8a710cd3bbe2fa8c3d1dd739b43c98c409d6714cc0cf8e7b90ca22c43e14e6d8ed61cd46c9c5f9083e1e2a6c8c86511621f626c7c533111f219c45387cf03b120ce4158760905f07fc0c181b890571cd42fc86850c621da436d87889047061c0dc48138a461c7c35786308fbf221c3ef47cd91621f32408c1d90ffb1f5c45e87ca897312e42e647ef8bea4a423f3c5910eb91f1e2c285fe845700ec115479d8bd211742a14703815e0cbc94a46738ce619c42ba46338ed60d963a0878a85c7087433982e28453039c76480cd1d2a084c6c78d931d7e08a415c82bb05a60b441678eb31de2398477086ad015e0f8c1f292bb08de39ec01b837b02a21e74319822d0fc622a440883650e06183c77a46339b26363c75f80cd1d2a08a41698ef105763acc1678ee105721ab41f182d11cc20f9495d86330d9d1e7675f80cd1d2a08a41698ef104f63bbc15c8d931b1e) (q (ReplayFast.packedGroup 6 0x50ce0e180b0a863070c0f2542f88fe15d29d9c0ef27654e762ec84cb273a14baa16c4551e5d50ae392871b02ce100c83e54298f964a2c42a93f3a7e6078aa13c6210e45509632b8466a8471a6425354218e0e1c8aa0fc1850131507605580dca83711d4280541983860762a0bc04908d150562b981b8a827195c23644f388e613caa08c59f281f1a5c3b0540d82020092a05c46d0ca613a21b1c06306c54b4e96985fea81302340da54078e6a1e22a02c08d0379500e1b487108d271a4c31854018cb64afa9ffc51b0bfd4ff62b981bca7f7216c44253f9830606f29fad3f50a654fde29893f58d0622042ff53f38aa613d29f8c0f303d54fbe2d581e2a7db017414b53eb8f9a075a931c5e724c549d622a85d924ea14c20d0c17d077206829f4c04908d54f9e0bc80ef033a4f963e28858a7c71a0c29953e18ae607d29efc6970eb54f7623980ef27ba21629bad3750a654f764248490a7b705949ba93d98bb6059438d8532a7af133c9eac8510fa14f4e02c8096a7a305e407788b0a79f10dc9e453cd812e4f2e00a816ca7931dac3c553c789ee4f1642d87dca787059475953c1a5ea12929dfc4e3009211b2967c04501b910e621c92ce8aaf155c4258490a77b18c49ddc4b50dba1402268c5ab09a14ee60e681fa9deb006c0b6449389263bd429748598fb6216445846af969e1e2227ec6af09fa12ea9dbc4750a054ed60be83c103454ece23984f4a763010c23453af8ca21d7a9d6c4b10b994eae05580e4831706440c553a1a742218a9d4c59712794e9e2ae893ca4db178c0b1926d18794e960bc81c303c54e8e43f93a1a516078a9cfc7fd03c5132622a853109924e76428886881fb176422a80fd0a614e6e0c48024a73307340f953978b2a182a9cac7ed10f219ea9c9c65708d54e46073836f1d294e3e22a90808e5712bc28047258e561864392538d8b2e182a150d23d05420d6a9c5c5ab09e94e2677a848ea70f4a7491e53858e821e2a9c1c69909454e062c58163187a4dd673d819ca6df09241a352cf84920ed2126c24d259d4db605780e4a68b17942c6893ca66b013c32d92ca89e712b427953198bae4dea986c69b0eb54bd62b78760a5e709241d652dd8b2e496295ac6bb0ded4a963268466a4f31a54937c475093d49a61de930ca49300fc02185429d47017c2ba495d88c64bea0c5c18b004922f642a884c90271c7440948b18bde4dd2455c59326d922a62ee9344914f17cc97a48a58bba4bca451c5fb24f12286290926e8bdb17b4934489f8e624cd22e7c5e30b9d22761c8936e912f17b498c422b8c8e08aa449c21f12b9221e10a92dc88b718fc22d4839843e4a9210cc2192569115e13a8ea283cf17cc0f34241842a09021b1c21d24910d7e10c8362854b08641af4245842a0912121c2150485085e10b82a48553085c154444b8896115a22cc44b08b113d62f784f48a671484299452f8a4214ba0f5c5f303d5078e2f981e283d317cc0f447838be21e0a27dc5ef09f513e62f784f889e717bc27944f78bde13da116c2130459089e1098226903320e440c47bd910e1ef23e9c8870fa51ea645187a8904b228c412483d915620f23f2c8ab0fc921f6455889690a3228442847bb91421eea438c8a710e11fee45387fa90f7229c4524873916221ca427c8b1109d2056458881490ef22f443b4837906e227a43cc8371125210e41b884290c321f443047b590fa1ed23d5c87d0f55209e44e88268f3322a43cc45af90f616ba43bc8770b5d21ce43c85ae8aaf21cc2ab487590ea155a438c8710aad4dfe32f8247842a091a9bec17f03cb17cc0f2537b8b0a17fe2f685fe8a83163c2f48540a5cb167c9ab5299841e1822920c03924810a9e10e82a6a513085c972525b843a4a62381c21f0e05493632c92888953087425446b5843e1ad2764c5f924b508e610d823888cf1134233446d889a11b2388c5270e2105662948158846f086c11b4233843608ca12ec21d04b9097e10e825e8c0b17d4302425b843a096a12cc21d04b1095e10e82568a93148c2a445438a46150a2a3c5230a8d12ee22884ba88d31134234446b889a11aa281c5f70a0511fe227847e856f087c15b45058bee1412280c5f70a01141e2fb85068a1317dc28447898bf21e223c6c5f90f193a560668e9481cf039c764436b84420daa91fc221247d491e0c3924c83f317ec0fc41f38bf607ca3ebc5fb248d07d62fd81f483ef17ec0fb478b8bf21e2a3c7c5f90f1d10be21787d6a6f3165492c524b8bf6492a0dbc181036d07ee2fd81faa6ef102c9ae537583c616ac27a530d82fa1f1e2c285ed03464c343e35373895e13a29b8c5e50c054dbe1c5839322714db60dc81bd02d230da9b5c42f031e0ec29b4c3bd02fa3aca988c5f52621226639a8760907f1b0444c883ea6cb1c6c9b2486b90d622da9b3c7130eb53bce23984cb091e3bcc427448d830e06ea07ecef5091903de07b80fd004930f62c585e318794d962f1840326893bae0c18eeaa6c74be40cd5361895e179c271535f840230ea9aec5f302f207929adc511269908d610d82349093229c42447d590721f5251dc07314754d663e787c503354d5e39c8760a6ab030c798443b88aa124a1b2c5fb08760d929a9c0d7004914c62908530a6a3030c0ed534f82c63aca9a6c4730921201e450880706514d2e42a87b69b1f) (ReplayFast.packedGroup 6 0x4e8615f82bd1e894dd615d82d11ee94cde0a98192a63f47a47c482c923314c5e025930b8cb24b2a978c179013e4d72936c04d257d331e03787c6995f01bc9f346658cce19942ba4ca78ba214ca64fc5790afe15ec5894c938caa0bcc9654be388aa14c25efcd6f0f2235c25eec3f50d6a0fc25edc00b056d2b862bf93d90d7e3bc456dc8b30ef92b660bc8c0c95ab176ca474ad388aa4e7251fc2ed034928ee20d82ab07ed28e6830852d2401283e59689f78f222cba0e2c7ff1015001e4fb8007038a083c5078c9f147232fc1d789de94732b6c51f85970e7249644328761195e038c6538697018601bc28c809d1cc1283e1078a3f15b6283c2bb9259195e038c0618c9702e205841dc8f10941f081c5f181790386259464b49df8f2233024b2c3b9187d07160e28cbc918b1ba43c741c5838a51aa3a9c161290d07163c98e6d1981001e4fb8007041e081c0e28aa913be17743a98ad3075e2b84462879115bd23162cb94990e72496438988650ec22b5c56a86770d2e115428c857b097e4cdc2494753838617744628adf0e2a1d4c43dc79115c11d4e397857d02fe17cc29089650fb21f6c341887b10e214bc2388453141e2b542ca849f0cee1a643a983bf097d283e238847308aa2b6456b86e70e5525960bf81e528ae102ca368ace918b05fc0e185f30bba14842cb925915ae39b45708765082250cc39887d90fb61f7c43988c5095612b43c18ad90da21404238847510e215ec56a41c5800e081c10781c513ed258697c819c838b25840e28965141e1e445f34a0f8afe528c38a81c30afe4d9464d49658afe058c2cb94990e72496438988650ec219dc34b84bf12ca283c5f08bdf00da146493a49658afe058c2ee817925da28ec9ba41c58be215fc0b185dd0a4207142cb89650e2614cc4318a3917ba283c0be873126d24dd443784bf00d601bc238942317bd28e60b185dd0afe14cc431928b25da50cc51c41c582c617740e2931717cd07160b185dd02f2071497694911d6507160b185dd0e2a071465149658b2e4964071896517ba283c5f080c30eb61a5c34a84bf013a0ef40368e5a92cb15fc0b185dd0386259420893e3286525969b28c9292c325845ed896529321c4c66392f117d1331e97693a097b725845ed83af17d12f6e4b0926d292d25961d78cc692c325944b081630bba4c2c5ee948f17b54c2e0b185dd02f24c2a4b2c1630bba259498bd31717b925964b2926d147125960bc931e92c3328c6638be70afe107c76486e92942323a0e2c4110eee229a0bdc06d033505d61e2907682e305d40068170800f27dca2080070f262b7205fc59b0d2a127a003d443000e52a4a3b9478800f1d94a2194a50e7221943c98ca912ca25840b185dd083232649b293d90e36100c0e181c5038e21b47788be510320fbc3ea88b30406063c0ef877d14820ec405f806f06ba06740cd839702f60f0c32080070fd648f2a52c1630bba1e4c6508c99291f05f438d948ea8e310742205441a8822b745708e6d28e151064fb94a5288251dc94a8cc4a8ef4a54a3b5441a886529c39c88651cda32b42ee94ab148a225ca208c9ca957080c5f481c326ca3272a52c9f728865294a54c1630bba52a46508cc3262f05f41e09316a9531e5ca3b8ca3295252ac5f3842b1d9152aea508c8f08523b22a54d4770f2e058c2ee86d10dd21b9c6478cb929422f9c1018a430a2a03c4a30887f110221543e6868309ee14cc2d5877703b152860b185dd03861034a5054a79cda3312a52c9f7294a39b465254a582c617740be930b9cda4c2aa1dc66904bd4c2ea1d930b1939528e0e181630bba14cc452886307fa4a2c9bbd3770881528699d93e3914e1f643bb93e2a93f1f4c2e7549d86d21ca2a4dc00b012d4bc63a084250f161d9c2cb92f0a933165c29a52ed82f2070c2bf81630bba4dd4299886310da4a2c3ea92ed03c54e869d08a42a92f0ebc52244c98af613229cfc0ef273d36460f28d910a654e867368a44a4db05e40e1926d187a4e0409093a0a92b011c06e5493816a0092449c0b51125524651c83c1148551f620c8440a87732741dc8ca496d304442844b678d660cbc15b49f7a8fa083c1038a9113ee2db25b1c6eb0df927de59c89f716d22dc45b18b67075e2daa5b1c3c116c62dae3c88b7296c72ce44fb876b083e1e3437486e716c6046420680ed1ff92da62ed857f0b2e49645b5943b16ce1ce4432875d0ec22da4389867700de115428c8492a877176c0bc943b16ca0594a47c3b91d6552362da893ca9171a6437f548988421102a43c3b9033d521605782b6a907206c3e054818dd61412a3fc043257d5106a208880a8fb2dbc3cb8b711cda1e4c5b9547ba8ee3314a3cc791198551de3cb8793198d51d607981e2a8e72b74a38c79715bd51be20f946d8dd23b22a35c797197d51a62058440a8cf1e4c570546582ee0ec2a2ac41328a9518e20d8440a8c317442ff545f8dce1402978c74125e24d0aa2ec6632605516e2b981faa8b3198c3258630a8af1034a2ac0ed03d1514e9818788a8a3092414b544f8ca21a9c318544d84920a6aa25c76b07e94fbe07793ef09ed512634d8760a88f03bc09b544581de078aa21d44315b6161465e54438afe15e456e54418d064f62a1fc06d24d150f642187eca8771c6c5b254398ca611aaa1bc45502ce2282a1ac59924b1)))) (q (q (ReplayFast.packedGroup 6 0x56c62fb85f90bf62f6463a80f3189956be091835aab5b014c03c55ab85221bf291dc0b5247556a6ad48bd9081a3182ad4c413081e2f32640c5f90bea31fc3cb8c80ab4f217c3c155a596c21e4c5ae523b8bee17ec8de8295028648eaad1c25b003218c28dec32d2379568602a9596ab3f01541234d458a36143c28c8d44ab3b197433e559b80ae0c94acb5599a5b2090aacbc661048956560a2829cab2717dc2fc86b30cde1bc2ac8c5f70bf21acc33186f0ab1f051414a558d8386175c0eb558b99021e4c63e55898baa17faa30c57928c1561e36f86b8ab0b2f643c98bd4ab0728d43c98a30ab0319f4abfc8790ff148ee02c8114a3eb19bc92d42278066089a8dec5f70bf602d4031811c9c7f46f471f8e2704f6378a8f6c59f0ec1470e1c1838722a146f68de8e2f04fe376a8dec277050a37aa182c30523da466418f91f4a0ff059c83f4305860a48ec18491bc860b0c1418991c2aafb02d419682b6aaf700b491e529f80d2018c28146c1a53e1b02abac0a52ae955e6019923caaef4abc2358043053955d6352830906aa071410b557180ae55c2ab9c335056d55c632f92d7861a0d5496b8244aadf183430886c0aadb210c3d6505faada417c1c69128aadb0ddc1ba9026a96f109ca5b53118b32082c988556b88e6144427a55698b3208340dc54b7840652da8fdc111085d41c6384836aa0cb4194838913d06f647eaa83c03d027e541aab3c38706e24462832d56720ca0e1c898556786de0dc48165565aaca0e1c1b89132aacb45041bd91fc8dc71b8c23d8500aac717a425786c908c6138aab0c49b0c9a010c23654478a1e511a9d7c649275d557e0aa80b3004955767bd911d05be4792aadc0430c9a126c235555985ca011c072555785ce5462aaac23f081e45b2aa9d553227e44041388e96aaa7554c132827d1d51554e76b826722e14d3e4cd88f912424d3c4e45551801e007406e5529aa5209ec13782871d1154a6a94828104d23a72a94d5291d19553e89382db1f11444e88991b322960aec8f15113aa9e0af41679112aa9f448c1619194a90b1acca424f4d9e9a452c7d682d123c53d36aa78f83059e3d32aa7c2db05aa448aaa6c03f0135552e005801b02dd5526134826f2239551e00f801101c955160d68094aa87195411b53f58af24fd2aa0c7511f3154fe3a891a6aa7b1efc44441f583fe07d2a9dc32f04b154e6061813caa6f3c8c1618f20aa6b031c0608a66aa2b1a9c32a9515259554ce87d917319263d6aa98c2bb05820afc89491fd19263e2aa97c0ad259d54b693381daa2b3445c8ac82c1224d54ae7a9915905b2449aa94c27521ed549e1db823f214d44268849527239a0aec899552785820b1c88c5525803605ca884d1a323120b4c8845523815a062406e5521aa420f041dd8ae2aa432b941e28cc8aa3f547ca90913707164092a90c389070e41a2a8fd1ff20be0e4c894551daa3a3d0415d8f76aa3b0b1415f9118aa373d8c8c482d12211546632a87b2aa2f01140b95515801e00445a743638bc2031c0ee41df8cde0d8a0eac1d50b4a077aa89c4f72a23168c2ff550f82b61e72a86c78d0f1e1cfc981550b8d324a422d3c5a710e1542602495078156037aa82c04b0a91540e025804f0a85540622e81c8a9ff10140ed54fd8fba216c3ed85f301de11cc43885a709e94fae9f587d8a9f71f6406185e127d553e638494f78ca21c8aa7ac5e90a9153ce0e68210a9e34bf497d8157009a05b2a77c5b70b720fdaa76c7911a3153ae344824b0ce9228e0618519026d0636925818d03f6228c2e4847d0a0506362b8818d0a0653a625b8024a9cf141c28285710b9207ea3cec58f0f3953962c784a6a9c70adc35986ad0df5538618690ae83130114024854281ef062407b52778c920a6207bc0f703ef06240fc81f7031a49da07fcb4f0f1d03e607c80ff0049022e04580830049324e0238c92a9bf103480654dd8156045aa6dc7931a35536637384af0dfa140434486910ade514a376c78b0dda1e32663c51d198d535e37386fc9b271dac6c954d590f21fb2974c20325d1534e34c86fca9a31bac28454cf839a07daa66c5610ae21292080c47d0202140aa65c2d3221d4e0e32586fe839302449c14189839206240fa54c98f262cd2a1ed43d0895531e3c88bc4a98b10740fb54c383124c52759c1611d6517b606385eca9830b4416f9058a97f1eac448538786b619049c3880ca97b12b427b548f82ca523aa11c595284552ee37385010b8e1e32a5cc1cf06d52fde0be817917ed3ace2ee8eb295b305f456c470f8e1e0daa9cdc18d273552de08181f6a96b1c6c67c54b382c615fc0e1809ea96315f42c38b10a95f1e4455254ad82fa05e459f54ab884e040c0fc53e1a7c218142af856126094f862dc85b708564f84a54c42b0f15529e3c88bc0a94b109c0fc4bc98bde2f22a51c5e70c11155e2f784730aad4d3e2ee817d269d52860e1935ca76b162c03793b4a92f1e446804ad582ca2b52a48c7df103d41fe38d907ea91f176c759409f82fe027c9be4caf88e632baa3ccf89058a46623d8d29d0f6151de2db878aa8d71c5c38a8d109fd30c44189830b1fd15106a20946d28d6463416d8f60a8db0aec16882cf1ecd51ae16182c51ef551069d0911d1e7e0b2488353a1a7423cf416a910ca7cf0aec16982cf23694f8e16182c723c9) (ReplayFast.packedGroup 6 0x5a1e3d787a6a61f092414a4139a51a04e2940c6e7250224f22a8c5f30aa121ce3a087888aa312b4077850f2c3a078c2a888730fb1027e0bc809f26fa0ddc98756858122129ab41c85b10d15a063738504acff18743168722acfb01cc0d1567b808e58eaa13c615284d59e690e838d2289417e82f913923ee0dec83556778c3618ac39156758cde0a6ab39c6230c561d14b0942a7852a0a9c14e56718e2a3452b37c0ab2cd559b669b840d19e159ae02c8112acd32b1c03889eaa803013ca00566788d2119c95780430c9a0a72b32c04b0471598e025963cacc302ac089565f8e0a1c8cb2ec6150e894e4e12b825900ce19ca989c58d26264e4c8de45a384b6019c1d844d38436087c17b44cd899a168c269565ba3a20ddc8e25655acaa0f1c1e08c5aacb3596458083c119f559661e283bb1615595e32a8238acab2b1c1df8b06aca7157c2b083b0a70b185c3128722a1bb016404a501b884a4e12743d0dd2036066474356518cae012495f564f82f25112b26d56520e640bcb25c36f20cd59263a0878eac8f156c2e6564584920cfab21c7092c45590632886530a9158fe2be85871a9158f632a92caa81b35c4a378ce881c302bc07040fb81f65032b1dc659047158e61338398ac6f08941cc46af8dce1abab1ac6eb020e1412a6bc4732c394ad633b92b48d5f4c1ca6b85c7096a1a3c3575633883e3b229f6d3ed053958c63929076ac5f109422044ed8abe13b29f6d3ed012d110e20f8442ac5b03b41a58138ac571afc06284ceac53107c220562781d21422936c65324d9589637994ccac47196439156218abe1584706561f8012002c089561d895a03bc0f193c509e9586e5f48cbb01de2912b0cc6890d224c0ab0bd12527c6465ab0ad1a90e9e4702b09c44f0a4a15d2067c0cf01aa00920dbc59302d206da8acd1592c260b4c15d91c0ac2747cc1639198ac233e242968f0c82b306040ac54158abe5052b07cf1b1e0e0b4c786560d844208741d9560ba3be47a42969050ac13477c8f084c123c9581e25384a10c9a4afab02c059007a026203fc91b123a009203ec07d000201fab01c6eb283558060c39404ab4710cca6747d788661f5a24cc6eb093155c63a0873b06d51816302855d0ac2140c2e481f297c717645f15545843a568aa47c26f2ae151b638d948ea6a317849a853db8afe4f6a3a9c17d0ea549d62bd927481fb15ec07e53f5807e55122e8c5d127e9470e1c591c2a7c70aec9f153a1a8da4e82a2bc17f28ad28ee2048a3aa833175ca0c4dfb8cae37eaa9dc66f2a7507d60c181f4aab302bcaac54b18b1652c2a55c20329554f662bf93d8a60f17e4983422b842608aa22dc03508b520e61978838a7ef15e42e893f6a5df060c97751bd8b1a46f29f0c20727c157fe0c39568a9d3141c282847d29d157f610687eea5df07fc98a44fd8e7e1cec98192ef0f1902de2e680b709f957ee256956aabf348647cc84c7242557de38b8715130d57d62c685e525f557ce226862b0c36164c39192faaaa706a42ba5529aa3e41dc1b79030a99b54a4aa95271a99a49c2af8c697053557be03687c6abdb0b0c72a55eb86de57a6af391a905a6462aaf3c2bb058e47620eec7d503b949162ce844d089e1a649224d918bba3642af2d1df1ffe0c1c8d749b5936a143428b89a6936b26d428889a4abc71134227808f0b3a1282af0cf791f460b047b255df88a2113ca2f40bf889a113c05f552d8ba254b4a3055dd8b22150aaedc59f0a4a113c39c81870ae936460b381c31b2157662cd9448a687167c9a155938836111225bc0fb096e140a8dec5e50a85390e06080c317c13836124842d076937ee29f846c886b10d49e446938d161a4a452c57f114936deac98e43061e0c2418a8dfb1c1a46f46db5593abb236dc183830d1c1a564c6fd55d983be37ec1818e0d2ae702d43599572ab9706b4ae54a3f815e106c51f4d8d9b1a38aa959c0490ca64acaaebc6e50dbe18c2aeac0af147d4b5e19c829a9c5f088410f83f888af015c96b4215842a115a6cacd951c5d550e00780e49b97011caa14dc99b8a372c15d8dc89c3b193c02382369b5738746d082c71b55387616282df1c39574e6ce8dd7059a37baae8ce2705b239026f3c66904b136a66f38da51b520b3c6ce4de7aba2376c16a8de6aba30b4416d8e2aab9f193c14995cd808208daae1c2912b8555d63f587ab00e937ae3d587ea9b730afcaba4d8d9b1a09e46f34d959b72365413c8dea9b7309ec6dc55cb8bea17ec0a282109b1319bc12e4d83a91209726bfcd891afe376c13e8d829aff0a0c13b8d7e9b13389c6f182791b112f0e5e18793178d57261958440ab0f16f42dd9586a9670ef4a594e2f9bb6360c1408e2eab8f19a412e55c580ba01641a14dd39ba6389c6ed82651bf1374eae28dd304ee37eaae2c26b04c6378aae1c6692b83017412e55b78d46085a6dcc2871afd36c633782589af709846db8db104fe09f46dc95b71af538b603182569c27050c224431d863a0c441838e12863b38b418e8e06ab7f379c71582631c0556f601f8098ab4719a4ad14e3f9c7e5704adf95bd1c4d570671f82611bb6378c13582831ba656dc6bf55bf84c2098c13b82791bf656dc6c455bd84ca09f41308e3f1bf256dc6c155bb80ba096aadcc05d04ad56de02e95b58cd2096a640c5f519021e4cad9c79118f9)) (q (ReplayFast.packedGroup 6 0x5e561068606a7e7215494581c327e5507e0dc941f03695e4e1778e1caf23192c3aa8722af1f12d4284578d802a006c08b578980165e220eec1dd10d95e2e1048446887f106c21f5789816a5cd2bc3c79318655e161049780af07086c10e82949bd737ac1154d95a72609643348d94af03102422450db853a0a5c02e825ea13b436c84e577f886e07349e48ec90ae655cc0fd577d84aa1e8cacf861306bd55b631c848900fa55b4225555facae0bf41195305a60a157c0de81b900b200fcaaf577b80825de63278238aeef08fc6295775847e0d248af5773a81202343e48294aee314a42918172ae67014c014812100f1461e998816710da1f540ea431386160c4c8c3555daaba5ccaa2dc0b728b5154e2a78553092148760388519019947fe90e913724060e048ff521daee245441b7921caee30db41ba9144aedf157c2b787330e6e1cd4bb7869524de1d6c22693bb0cae18c43c9896c865308fc194576f8e6a1e4c656576d8a02141423e8112aed7004c12d57698e525774391576784f655e2bb2c0a301955d8e02b830d04895d8688d913f04de43ea84ed091212a0a1484e575fa04e0dfc8a2555daebe557416782d11f5d5576baf8f8505b65572bafc2dd05be0b4c7bd5733aebe5ccc79f82e12ab95cce16b9732aebf44947a782d52299436ebaf827b04ee436abafd0d104fe431abaec673285d0ea639883a8aeb70584453443f881210fabacc4ad0a1e03c427b934b265d5d5e0aa816cadf3148c2938728957b1474b7c46058a364b4ca2b43bf8e5e0efc96d41f3820a181410285b50b72140c2b881f28aab07a40f385530aaa16ac2d684fb157a1e0abaac5152716544cb7ac87f2de95d4e244844aaea30b9cb1e574fa0d641dc1c790268d6f1adc15b574d82c64bc2b00c2092c01168e1d686210e7a168aba5c163114d5d2620581e6ac1b061c39c960cadeb07a40f3854f2de94fbe42a928b27dd544e3ee951310b6152c27c563f802e0074089495d8e3e16444ae4605840a1812996c4292659329e2bc8ca6a8071cf4a0145838b0658fa5f1c57b17c5581609f9604aa47148ca9154fd8a2653f24b2c17d12c9124e2bd8492a86f15eca1b4ef38a163bcaba3c3c32bdd54462c0851d01de5442ba2c69701395d0e3848728849b1084a28944d049a010404b52f58aba4bd2673c0ef01da339aba0c76b280d201e076834d047e201c3ee551188e65442b9fc68d0ebd4e2e28a938a8b4b03cc2d2573d82ca1742b9dc5a910dd0fd61fa87090eb15ce636486fe916314540778581112e11cc43f951110aa22c2b9bc6590e515cd617e965705ed5cce16c8f44ae631cdc3b0572f945e01bc631572d8c9e1f22125c24b05355cae1ea83b4ae5319443944463a616118c96557278d2e0a72b92cf01025a3fcab91c5290a4e0daab90c04126155c7e1de889eae2f01b4b8b571d8e721a5cb10875e8a8b16442a2571b8d2a128ab8cc07324d15c5e1de81a2ae2b33ec2098cc8ae27006400f844f0226140ab7fc68d0eb54e2e42a928b01de07a40f385532715288e21696ff14451a1e347868681c3011c07046878d0e18c2b88c6bf099d5c3e25b8024ae1b149c393570b85261bfab84c699093d5c1e2578504ad1f148c2fb84af0dc65a3a319c5f70c6511962328542ae0b03a4b8057038bee12bc37192550d921b0c61c5701895e5202b7fc253068d5bf641e888ca7df03bc9f7855309f15bee257941aadf301bc09d55118fba4a2c42d887f2a2213d2193c1e7064e495c3ee45a58f121e2c368840b2a26079c2d285ab0bfe4fec27b53ff8ba64ffab47d5632d1d5bde25786e30bee11d49dd8c390d92117c92a4c398c6249ec61c56f58b4a17fa9f9c4ad01de4fcab79c06f026d544e3ee928b10b621fca8956f18d1e127a983c4af260d5bbe23a96caaddb0ffc1b156eb881a070c9be485f90be07aab74c3fd28315b9e9339418a7fb157c9fe56e582c614cab71c0bd029d5b8697e85490b1e4abab6fc4fd0f154afe32992beadbb00b4320822c9bf701346fd56db85be434ab6cc29b052a1a4496556d78cb611b2b6ac51117662eecb69c4af2c691fe641b87f8a4c310b493056d1809608cab67c26d2b415b365c9816517815b2e08386eb0a0d5b264258884ad8f1b3417f56c58bee12bcab186e324f61734080823aad8711cc285848ead830d04b5fc3452d7b018c12e52db82fe103496d56bb8ca6194497d56b9808a05bab5bd2f726795a162b7855f0d325a12b5ac17f03d55ace046814ead631aecaf082cd05b2462ab57c46509c949460bc925103c55ab622e84e4ad57016401248a18186115445056a988fa497aa05d40b09c95a9e2f080c703b54a36946813a827304e40f3446388c61522297c4550a5e13cab52c18901bd4a0694086e70b6a16dc28096a38ade1e22b50c2b707f513ce28584f2ad3f08ec2e6569d8c621b0c25882b30d715a0e39285c70b6e5084231865109c552e61f883f70e7652e2a14c0ef095a50a40ed452fad0614bab4dc4550a5d5a663df886c8a5f15f42ec852ead2f0564012536f885a4dbab4ac6bb0df5038617280e088631d04218878ead27194c2334aeb81da03bc57544bb8d6e12eab48c50f09955a3e93d85cca45348a42638faaa767146425693b2ad1b15943c44479889e11e2b38c7172ce15a2e2c6818926255a263298649093d) (q (ReplayFast.packedGroup 6 0x151c2c88f051e46031c38b8a589e471c5c4fd4f0594f6031c5044eb18caa20a436782610c4a4e1439487470d2e14acbfa90bc9c9f5fbc01890d51002010402780272fda195415c8f2f1c9e3ac479c88290d9e098431293850e521d1c34b852b2fea3cca758d7ef0062435440080411c9e013c79782b92fda19543e48f050a5a3ac412681331e613ac6a8c87130082393c32a87c91e0a3c8c027800d2a0a151c2db85b90abe15842c785930b221b3c31286a71e6e0c247588f2706d63834794838b03322b8a758c35d06fe0fec75884190836548479450d5a1aa3c8c15d8f20a1ab0b4415f908e90030ae4b1e97ec8d3f0ae432a86ce80635fbcbf682b921623c9416290910062013cb1e403185720b1484886550f92405401886cf2fee435c35390d50d3e43342968801049a0314681838b218d200686b90cd058a424415c86550f92405401880a50a8e1584b1e80411d02190c32a87c9202a546413093152ff20aa440087f32546568451b90a509120a3c86857f980160024180832102263f3abfbc62510524c2c9c2872904c2013c02087470d2e14ac8668e8121a25fd631c848908b25fceb7e8680afe3189436745378f924c2c39497690a6e540abf7c2b901c55fb615c97eb01c65fa2bf5d7eb05b20b3485857eba17e0afc86957e99e4a3cd41608f22afcf4a842a3548d830e3832a0dc595291a506a9e0c59b278151262cd873928915f96852909104ce3a02bf1c86519f95f8675195bcafb35f645f15505809e5412333c5230b2215d41da87610cce1a5c92d56e3a73615d2265d6e309955f7e06286bf09995f76239851309f158ae256962aafb71e4c4c8453182c614c2becc86310aa13ca924c735279103de08180f7031249240a356e58bba5b929acc16126b20752bebc0c30bca16349a887cf0f8a06740ad93132d163972a23c0c327e61edca2357d5807a025cbe9c01301bd5f462f384e483af17740b181d6af9f1a6cba757cd840e1fbabe5c6d30f055a462f080c32d215f269459430a733060c0fe9398af8f082ca704ad38b0e1c5456954a5830607fca5257c581da5e6e20981e6a853070c061850f285153fe06094feaea70b6477255a38206568a9bbc1c326ed5d3e2cd84a6a2db44ec8b6826323a5599632c9664acf3088410e83aca9bf18e4ba954c58cc21a9418d979a910f0954955928f0c22221a953d2a7048952ee2f4845d09c52a1e5458793150d169e3c98a0a89f71f7442d87db0be611cc07985a709f50ca61a68328a7f704840ce53e386de48425ffd28717fd4d06110821f07f54bc638d8d5ca5bf300c943c7170e3630aa03bc8430f5a01da5ffc71517fd3a8e0c28ea29917322c8484c8d859a441a645d0b1058a3c92644d2870e2a0932642c21d043e0d0a567cc8d19122b3c1068c84991332340ca8c85190f4d140034c85a9464b7c3f78c8b190e4e5c642879119221c54b4d886310aa18242db860b0abe1e2436886e709e6322296fd38d191d4b1627985810ba64fea8fbd1f727ce4f8c8c651f7a23a4534160910c9b2315fc0bc81c302ce5d6c97883851b212276ba7889d2cf10e3e1c7912886f30de48ff4eeb9dd60dcc1c4912a9dd744e41be91f68927146422a8492950b17749a04a8389fe0462540c1fd1dd5080610094e094ff167ca244a69805618dc244852d08b25bf433f4a5d805a567c962923c949b194439486310a7a4b7a43ac20729891d262c3851310921f149a6874908f1155e239858b0aae21d43a883ef08f1286e39c83b0849b29741268a832f8a2a1420f87170e4a364c2b7929514d21dac3cb8a81265a52ec9f08a4d14fe046450d80f329bd5f16126879115055f0e41192472f8300fc0b957bd8e7210640c383b125b7167c29a92e50c965272502c6150cd21ca43af49eb876e4b6a126c24d150239b43c98a84849b28149c68207143608344f58a5d1cda2a1420197bd08261044526824d14d15efe34b86fca60b1014b534e77880a29ce35f8fae945f10a422041f9885607fc0c181f5260a07e2126ca051dde29744f5817102c209345178a73013a0f0c73b424d9dde1ce434b824caf7b2814b90c5e32eb54fee9fd85fe84930924a28972105354eb69d68630af7701a412d57b98e6a4f3abdbc82b0ece501a0cfc17d0782067abdac6c90c614c4e2f2924926255ece324875aaf630d4c40687f32b355ebe20d82b6a5374a6c44356418e6a1e3a97ed6410a924bf426f858f27d15cbe196866924b559a6b348a73ae5e01cc0368a72acd359a4588446d8c9a11b2bd6c4c1090e112aa70c5990c15480e36684e685c70b8c12e80670ae9312e625879718913f2e7e590d529c23f527e5cfcb062a0c948524fcb9f9e0c3c7e550698026002c04c439185ce573a1c6d0c904c642a21bac391071a480c1c7837520d10e46bd6839122a20dfc895439186ee0e4489b57ada04a40a41bc9030a4070e34830837d20f90e361c9838d06f6480abd5cc2f0f2230c2bd4cb330f222cc2bd3c79729915e963cb879115115e8e009800b01295e868ef914704c645e26f5c645072600dc1164805805e37ac03c47b581524a2407ac0f50f6a2012bcfc63b04595df61cf977caf3b0994116579b848a000c10b5509aa12541c25053258c9a1a7223cc5892649021e2ce8479004a021c25057998ba6146c9bd57978dd61beaa6ec05929b9) (ReplayFast.packedGroup 6 0x3bbc0c7842f0aea0ed4333806923f65d72171c155198a10746478a41039a17eca3d8713196e1c7c38e85910a462b740b0840312ce258c650817d07720b8c2b987370eaa4ee4318927b1db612fc1ca88170fa60fb40ea819b08f2030c0358ca9196211749e0439587320e54111835d052e224c1fd4edb877205f4036819b0f821f0c40d88152e3e0e54567835d05660fea171cadd19420ee40be8a4102aa51ec432876119521a1434b847900de027417187c31da63a7c40a83a5072932de2018add2886001c65e88a915aa070c6508c3b17c9328e1018a44993705c480c4c8f8406111a4b4ca450a3a32b23c2c03f27991d0675b8edb0262048c37584f7196d1cfe10484488d1f001c2234605883e111a2e5c5d30c0913f62eb81c325a64cea1b2c02f29bd07e6104940482ab0554a3781f917ca10ac22382030ed6364c764977f039a15cc37383fb03f65e34ab841f9a8de05545678e6d03f251cc94a8ca119325b5c5b741559cda07e4a39896926c651bc2ea8797191e05545f392952c5243341fe8b7119361034bad42318d1e5ce20aac42b088e001c1018a4306ca4a546c9855f0e7e1cec27e869121b6196432a865b04621bdc2a38785247e05b40aa977f07f50d9625f90b919461d041b2818f076a59242e591f503f542e61de90b8aefb05b42a1576d8032008c0c99612aeb316443b0534b80de11cc078851302764d2c27c5505a2e209ec8af4cc384be0a6a65cc57b0a6507e6736946f19722b3c4b38963198607e45f295052e9a4a5420f8ec919421b9c20681191ffa0eec64c4cb98f2e39b465c8a432e9b107cbc54cb9a8de39b43cb896926c607e45f38c8f01da4a5420f8ec9219a1b44373840d2eaa32e2ba5c6e72c655bf60f1887f2c83153c2ff545d8e6a5904a2e878aadaf1034ac056a3a2c23fc418c918cad1f013423441e9a9fa07a273fd3970c0617940034c97838615fcba64b65992e39fc5b256818b0a1d4aaf7c17d2e2d22462ea817d12da25bc85e95ef198e224465a8515195a17a4b7b8cbaab5b17a4b47549182fa5c7ca489454ab03178c201975aaa0b03a40798cb70dce50feb4085070b8e5a8a4b4c9630f2e25a29b1c9670f2e25aa983c2591c5a095c311800903ed4aa644f8acea51f070c9b2527180e6058c93a50d78c961c84310869ca19b328c3cb8ca0a18708345b750bd8a3650fa85cc17d287e331c28d8515195632cc9838cb88927176424950b380da4d8a64bc161192d42c63c88cbaa11f1e445225015840e30ea809c5dd2e953f3e2f09428992f058c64b4fcd838605e461f4f318abe49622abc5ef0a2601bc2ab4e7f82ca05845b64a698ba617fa51bc6d32eb12246660946d193919e6029848900f252fc34041ef87b20f6c95d40b38c72121422596fd0cf100e60f780b32eda0462018d80300720b040189090911b1afc57b44d78092135a445c64d27d103d6054832109e203d4154483d8cbe09cc9544031806200e41609241219900c601c82c1300600c4848407780a600bc31f84872f5a04a403b4031806200e416090d100720b3435d97e90cff0ae485844638b264bea018c031090a00e416090ce806328dc01c82cd0582600c018909111363c92018c039300600c4013802f04c218fc16682c105724244740930b051a3f3486b90a5218e1d3c32f8f31251d00c601c82cd0582600c15c80310cbe424479290a5008e0a3498590c71d02118c86b403184c218fc01c82cd0582600c15c803121223c947e680471d024c2c86390d70e9e29a433f901511162232018c2611f9e18fc01c928f1cfe2234448883d0f56112c25e826100720b04c019091214a00c4146811f2b5a3a0273fc2611cfd3f3e31f95809f9b0ae48488f251f9e0104c044e7f8c7e19f251bc03905820b2c86444638e9e18fc01782892fe61afc2254039a16654142319803211e1aec15c80392ffa430c11987b30096010432790131cfe49c485e838b051206645604039b006423ca8290b90c7e118c24082610d760ae4bf597e9008e4c2c86192cd0c9e42f43a78681111a20f401c90131f9a39fc04880932fda15040b84039807228daa82d803211e490615c93349c9f0544bbe488b907a3f3231ec5e92a09118ec01908f0d760ae4bf597e9008e08cc15c9803211e1aecbf597e9008e4c2c861863d111639fc13084630f92193c32d90bd217212247e688411122393c3404fcd805e122422c94df0a5612f40b9801b08dd118e15c9803211e1aecbf597e9008e222c73f90131f9a42e495796d709ba118a7e6c02b04c20ae4c01908f0d765facbf480471f9a210c3d690b303325ffc24490bd2163193c9664fcd8572600c84786bb2fd65fa4023930b21861afc920488bb006423c35d82b90082573c85e86352fd642c4bf4930b2186601c130828d214642cc32f874f0cf6222c12a97631f9a602609f941cb00f0ae4c02c0410465600e16982c72161600600980dcafff01ec03e8053023e50747e657fd8572196496697fbafd65fa2bfcc65f254d5fde0219438afeb130c0978a70aaff55fc84782db216955fe16482c5212d3cce31287289e6355fc33f4f279e4e031406389d89e4f27a40608a9a9e0b4e143674eb19e0a03040628bb09c9f1d3c859480185725fb4bf7803121aa195440087c9004e013c0208e4f057e404c85c8e7f025a3ac4861852d049a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f6c3e6881d193205fc0e185e3097e0edc4f583a7159e1e7c20d9223105245b207dc5d1097e09441ca815505c651ec2cf881301f64d2429a8733282a4ff465095cf193248fc1db881b22ea43ec1be916881f705541ca947b05c603ec4118ca125d6204c0da95cf0302174425f8251193241c41db81a90752206e11f8acf0973106c22343a9a1f60dec8b441a9a04e40d4131904e81f70554a3d88130eaa1c4c1ca8cc50d2a32a434685d1097e0944171859f12da259c4b1815b262e11242238dd307fa102c64c96f90832328439883b71146290407d81bd0e8205dc0c0818503520ea465e871d0a7a05ac318802524f60f6425c43a98bb632e20d4c3b710c621b440d88192c720ea207dc68d2df2056c3aa87130d2a32a43b2896712c6167c01f81a91d4615d423f80fb0e3a32f42ed857b0a66218c77888bb11661e0c3be86d12d2903ee3188729096a1b740b480fb0a09228e6e9811f00e25f843a0489f8e1248fa409c2e302aa51ec8f6941502b61d6c389839525ca3284399872d0ad615942e884bf0b3e33144b6876512ce258c2248447081632641db88130e3e194465e86f70bb61b443c188bf11821a0c40e85330a9e106c95448138e5214f493d83d91026293437b425184a217461ca815512ce258c2e8425182aa51ec171859f12da2b7444f88a30d2a0942451c187037a56ec3dec421088d09461ca8ca902aa0b8ca3d859f113e14d43898739030e331456e868d097e25b43b2896712c6430c10481ff0bc629045f2807104a2096c21083b108821c241fe86312bae1bec1ee86bb0d860d143be8cb101d222dc3de88a284a312fc004825100c601740348237159e03b46bd8d790ae9227e56e815528f60b8c2cf8395198a25b4650825904ba570c0c28063113d2b760aa947b05c6167c1ca8cc512da47b497285731942096412e806300ba227ea5281bd03762f94861815b0bc6070ca1987d90f9a227c0ec496f81de54449c596f492db1cdc342876092d31084add4891912247548b7826322792246448912104d643fa448c26504ee458a1cac1550f2625bc4b683950ba351ec9ef869705c65044238c7370e66108e37f944f0df90e560aa8793072a2fa42ea82e328f6167c25f84231dde4b9429a86770e2611c44b4854d8412124620c844688e33bbc65685810e72061c2cf85ff10fe220c94588490a9a08245b98a45038601c42a9934d0922078c65d847101d203b42fb857519221704a68454d8b021ce40c3859f1046491c0ad806b0ba24d342488cc1197611c429185f70ae9108e25f81550f2632942118b7302aa1e4c1ca8be9038615340ad889115ba1f643e694190806327256ec15517d205fc171933b03ca078c648840b01d2111c10489690932586a448c15b02aa1e4c1ca8be903861c4c0bf85d528f60b8c2e88cc10a7e327420194190f961f34945888103ca17fc2058581088e32b40d6971a8a9b05543c9839517d2070c4488c9126761f6c945881d10fe2b7427e854d13d6327256ec1550f2625b44b785d528f60b8c5b78cbb15ba29144b488972ede219256ec20925d606d42b88181030a0224b87489182aa1e4c1ca85d528f6224456e8b6f19761bac37e8695195a25a428b96d319692dbe0aa947b05c614542888a45195a0824a0a886495bb25b44b794610bfe33042c0871d0e3e32b4aeb893a912305545f481c302fe0b8c43f888125161f340f281e3081603a4a31844707fa08240ed8a452c36030c37597071969108e0aa8793072a2fa4652817f12da25bc2ea82e328f6167c9a4875b265215bc399868d0d2a18c4656858108462244a0a82090bfe2dcc522887f038613f4458928b192232ec0f195d7096a589a448c1550f260b8ca3d93490ade1ccc3ad868d12da25bc2cf93290c621a5465684230b020e545f485d502b622445b985ff11021f34a0c889f87fa518a448c1550f260b8ca3d93490ade1ccc3ad868d12da25bc2cf93290c621a5465684230b0232941ca8be9192213f45b94395a5de0b8e0aa82e3072a1e4c64e4817a5ee0672211c511277632ea1cac15505c6519ca3d8395097e227c56e8423194a2dcc0be83c30b0a3f3461f8be90382107464788911489108e1e185850e722dcc0b08fcd102e2fa42fd8423031e199c2174add92da25bca338395097e0f0c2c28add0e723bbc2108447000e148c2c887e70ec21c7438f86850c62575c5b98fcd05662fa41a085fb031e47ec128942e95bb0f0c2c28ca516e63f344b28be903822244651868e913f1e4c171489382fa5c7a40bc00719350e569ef86970f261c4ca33858512de25b45b9840302c2205c0e081c317d2107422380070b221c7c3b085730e721cdc9dc8ca524f65a041dc8395102b20543e14817a6ca25946608ca50b224d5a3a0ceb71d3e098c748468f884e111a171c155198a2b74a3d8b6f05c61d6c9ef8695097e32a403985891932100c0b083c31f9a2f943478ca102fa068420e87c10f86323c40d88550f9a290404e8965113e075476985ab159e1e043a0468f8e72108c3f3868e85c71c4c5b785e302aa331456e896712c651ec64c840302c232dc2c8871d0e3e0b8c5f281790386229c0ec840b0822104c3e58ca1159e4a2c39c95d703c61d8407486850fa74b9c1a242e396de0b8c64c43ed88461102171c5fb02aa51ec3898cb70b22148c20e82e30e72) (ReplayFast.packedGroup 6 0x97caf8517580de01b44a4516f90aa5f722d2c5a512f145b628880bf136545a62158c8e934f269ca8f837306fa5d7a8b1c87f137d455e3c9897aa28b1e4c470510f9e5e248287fc695013143363c98938996f32dc88f910f057e3d1a861c56b0eb90e3e8ff90b9071e3baa85cd1ff070a3baa858d2d32861423e3c989a29ed30e1c86c4f2f8f26249a77bc59f282215cc0fc4cc58baa178c4904add81de2b72534c20f271915460bc85509387083c46b46078bce181a4e0c44d0022008c2c885e92ef926fe2868a68932f1134008802302da46f24c2c1c325f24cf24a5c739129524662c887392c2523d62c9854291b323644e189c1123223644e180110046265c47a8cc5130a59dc0b6871702e9265e46c89c50c56186c3908d79132e270c4df87150022008c4c2817302ce0eec83b4d798022008c0b995fe938b1794af949c18f2e27024d3d51f2a520dc41bd9144929717d42cb961291b335e4008802302e635e430d862b0e5227144cb873911b24d2447a492f85265dea46cc919138a265c30d862b1af21ca44c289bf0e36059483b83c312964b444d393d90d062204a4c89c10bb6100c1bb901d112e24bc10188d8938b35e4008862b0046186c4e289c102e63bdc47a95690e524caa77bcd79137e2b544c24ef3840630ea6bccedb1af139fe39c8e7e95b71aec56d4edb889a004401191bd2bfa05b273fc5fb031e584a6bdc57b0e3622a26bcc9c1138b39b43c989c499e3578c4da4cc5889a056c0b191bd137d32fe0e194fb286132ee2c0935a996f32dc16882c5231d32de7be82bb1ed132d6356957c99631c541bb46d9aa7a2af236bc6d70c221b62656c3c5278532ae112911a9953162c1e28fcc994b5adc0ea496382f2258a651c79713a5326606380c114f9321e7d387511f792fa65f4874b0e9a475c89f82d11f412fa65f48c870ea245141688fa6990f455c1688fbc97d347c43a891da8ec71b2c3b14803882a200c1544be18cb25d0a5eec4410892050c0f683312cd52dce3c98cd696df05f4a434b6b8e0a59743904b399ef23d0c15d8f6495af2bc43c88aee957f2b5c55f806f18892b5e036807115cd29165228b82955327ac5548cf0959f0ee40b0901895531e446774a458f222e124f5c7930f2e33ca4efcceb0f2233b2450c6cd0df521ee749826d21f9215eab2907290972f7415b862506d5211e14a943b0539211634b86fe90270444b8047d784ca475a347c739099513e639e8369076107f60c181fd0fad132e2cb940e84935c7434b824884a3143ca2341e5909a133a07dc1e5193203ec56b8cad1cfe08349cb41e581f607941288195190d09460f280fb041a27aa0f2c4f903ca215c25e80fb0fde12044f589df10262dbc08f80c301c63cba0f2c4cb108a03ec27c82511932079485885e70fde1a3c84781f3088e112420583fd0f2233048098be88d1f047c071868e908b03ec2f3825119322282347c51926a913e61288c9916d5132e30480fa891f01bc2c3817927ba1d4461f41e588e609442c38c9901f617f465281e50996144c037848f108a211c9458855109e4f4442594a310f61a3c56780f109f213d436984ad196921ee59c969117c1212e1288c9901f6081c3c88be8899709442c38ca519322b5c5b980fb148a4d1466085dd03ca14c44348851109606540038ca30a165b0c03584ca83cb094464c81e510f6204e1288791193203ecbe38a4483cb215c65282510b0e326407d881302b627ac2cc8ad716e6178406196911de62134035885503764ecc0f249eb84a2326443d481381f6204c4f587ef1952081c5544ca9abfa03ea4f5c51310ae329423982510b0e326456b8b7313d6330256bc79104a127ae07e80c30e964e7242bc0fb19562b5c2f389ea9027329407d881310ae32ac6544857a766215c42786832d222f8c5b64ca581f64d1465289df84a23264655845513bd32ae07d820d01f6094464c86070bce2282654c00729462b5a652c2511932277c22a80071947094464c80fb294622863c88cb484a303ec1288207114132862ee8589271214c2450c2511142326e2b093149143182c07d4205840a4e3221cc18f0e7210e2128c251114116a603780ef27ba216433b87610e5a53f443885a928892b7e2d488708caf165c301869510ca17943ad856f0cad293639c940e914303ec5f388a11499290e2c4931c91432dc464d8a4301f6070c4508be515bd228629580fb032a15fc0b18e7f000e32aca5188a11965326e29580fb2f8e2dc456f8007088e112420583fd2025326607d8be501f6321c3024c9190de218cb4d4c3f81de144c239817927ca11e21cac5df095a143c9f980c3285221341ca4be5841a53825b7d68f276206d256ec0c31ded29369a28cbe8a5f1c542974a41aa064c2a4f5c0fb268a001c30449638b1201bc9ee48bf843a086c14b48a38bba310240dc1ed0231195e24f974f0cae51fa409d34501f51e7e2b787332779174695e975c874f058c0378be32d3254e21cac779099d0dde0e188a484a303ec9a2825105c708349c6425181f6001c9c641e583062fa20dfc1c328321ff40f241a98386030c398943302fe10443ec87db0f9a2074ac6935106ee0e0c1d34155837e0fea07dc2e302aa51ec1ca825101f632840c3873908320ed207dc2e3072a055407d90c303fe2f942e88251198a1cc4a1984110fb2)) (q (ReplayFast.packedGroup 6 0x5e2c478898126f621fc440928b0f9a2454473c1612dd24dda458c58109e621548b144cf8392060c46c88e7099e22c473686d111b225ac86648b18f2622c4ba0893891635d044de83951e5d07f60fe89bc899f060c0e484ce8d371a6c04a44cfa5de5ee446c88e712921074bdc85d50a2a16149bd88810f9a213c34188b1126e133cb1587931379133e48384cf0ef6257a267c4ad099d241e483877b88121102267c0c302c65b94267877b03a924de3c989ce9163175428a937b11061f14440884f083a4bbc2c88e7f116258ac48b89952d02260a458c44d002218ac011816d06d6577493f8409120e2564b40895a8aab03cc36984132a2615520e4c18311620724473ce6d228922c646c8183039217f400f801911ce4bbc08a8e6d126e33143c9892727ae1b4428a8623003202fc4d9896f1162102c0bb817f13461ce450d83b52822096c1a283dd088125ae9eb8f2e926f4bbc73690cc91cf060c49b88e72f7225263c988fe91cf23644e088f70022008c0b788e3039217f400f8019022a239c10880ef1f82059c47749378306254c0e48019126e161446c85150bfa18ac00f861b198a27042ff8883111221243df8949187610bc39480e9022e10e48ba813728c61d6c2048677000e32ec0608914929323644e0893712925ee484749498b0a14542fe8cc50bfe220c3e288810d0621fc2f780110046007c00c817d129201fc48a852108e65ee44378731124d25262c296811292058c4c3494982fa5c5c52189ab12925b9434b936692a702fc0c14937839217f446c8cc5138202fc2c285150bfe21fc9458011004605bc2fe82110032025c49b8179288a22c40e18914926f24ac481893100de058c73744f7881650c2189c0f32f35082e2f495dc8393082c0e481fd8e6a10d20e4c20b03fa106cbc588d9089a480c07d8f2f0f2645b449c88ff080a0724b739318841707f446c844d0c4e007c3118019023a39b4378920301f61bf434b879322da25fc49c895701e60d247f941fd91b2189c31180190406568c61d825f2f721bc420e879322da25fc8738313219d07260b08992830713dc0fe89370406060c27b844d240607f449b84f70306072410594a313a1082ead1801f0c4e0adc4b580190c4630ec12f897d039a17ec018820b087f42fc856830321a5082e292940f2575072627b81fd126e568c00f8627056e00643118c3b04be267c4be81831246114446c844d0022008c9ad84e5139a179c4e8820b0a224f344d788fb02de07240b18953047e4042105d0ab21760c0c86741fd924607f447d81c3041610fc3e5928b26ba181e2058446887f07f49b188fa841707f447d88d91246070c105876b28521f2c945898f265a25f2105c4f727ba083c4e841fd89ee082446c84f703064c444e895e3135e1444311861b03fa254c34e844d0022186c9018237219e43bc13d909a83fb236427b818326222744af189af0a22113490196b312d6248c96880bd03861014a9689cc830713dc21f818303fa24dc9e1820b11b210fc27b8183137651bc4e8820913ae16042398481095a17bc4df887f11064a2c42a956b09e603a43688607133e05fc3988adf0161181e00886230c364dbc93089530d3a08dc84e420b887e5f1c27b4183887e26ec27b88d919e227442fa85992bc626bc285820b126e060c9af8a812ce5082e27b820b11b225f4303801f0032078408e8fd299e3248c21f92ef126e070c46c84f7137610fc4be92ef126e33c430384ad041212444be86230032267c12f933b278a4e8a303c0e901e64e6449b443f91b226ec25684f70c46006447d860713a21434491931910fe4a2c42a938f087e25f44c789371876267c12f93a301d21074a6753a3889a55ac4d781c9215608fc4a9498f82f2070ca3a443f93761434491931911021f34ad18937131e070c0b096ed087e25aa9c7c8fb1376236427b860713a21434491931911021f34101893726c7070ca144607924626ec10793970fde26bc28588fb089a004401189cd02de058c9c744f78c0e236427b88dd11f6248c008801f003247c495e89bb01be26bc04b80c30a1e4d8a43ac1cd10e913de46e860711f6274446c85150baa4dec44187c5274624dc27b80e9085e267c9f2892289ef4e8c49b860711b2007c00c9405022e23ec4e888dd0a2a13dc9ee84331d9113de3688923263221fc44088550f9a13dc2d594298b9e263aa07c76b27b950169d18937085e267c4e889230c0e23ec46c88dd0a2a4c6444187c527cb5a044c753a391ba181c47d89d111b2145407781791246070c9d193188c0f23649778607126e237449189d127ae1b44b1993dca7af175c0e1851501de544c9f796fc8c0f236497789370032007c08a820d0c0e248c46e8011003e4f5c4dd53dd8f26275a9ebc0df15b94f4610787eea79b145428888dd2787578c4d753bd841e528a620c5d718814e2e38a89c8a713236c47c80110032025c4d6936380de39829adc44d08a217a427253578f2226f298ec91d049a26ac037825099471e4465152e7a362464c1679110a57b1134008844f0032165491192bca5a712b428585e12d4e031c9eb48e9a2ea23a2901c0d924054b462f495f2a57b025425052a98d9a52ea6e7c7db1b9e21c2923d1bd262e57d2911c44d089e1654b8451f1889a0044228801f0bce49649bc858d2816138c36680dca3ab) (q (ReplayFast.packedGroup 6 0x132626490af0612428a264c30f060643021bacb53047e2e1a0fcc36f2121072620e8105299d060e2cf81ff27f105d60b98025030a22aa08ec1870b2607e207ec1830392328cb1986d1083e4a5431184c901fa1d240e181e111b2007c00c8375133651bc08e825f12f603cc206933b1fa23f9c3ee8209047e216c46d894f2fba05d2264c1c903061d1c2648ca31b26157c27944c98aaa15f4264879711f115f694a8ca289931e5c264934e8aab1e5c9c544c98782266a0e4c62b0c36060c3a381c9268a1c820e4c1c9089a57d407e8749030623640088023099208342aa8791139e364c0b994148aab060c07e874911b2132422685550afa08340e1871526ca43b422a9435130515562be81c326ca2602264c44d2bea0044011816f0aaa23c426489ab02c64bb480e820f11a9155622695f510b221c4102855490e321c41028011089a57d4011816f11e6058c97689c3203921c622695f5040a26da42cc44d2bea52c428595f710b223dc98e820f21e121662858011089a57d4011816f08aa4e7487690850186083c0b188c88e93060c226837512421d2438987152bea24723a4c8e7122a060c43a83751242245c3a3844d002218ac011801f0c3600643a4820f0e4657d4876845500fd1d2643a891711b2239c48a850b08e603f40c183751242234447181790b1607842f78011003e006408a88cb012e03bc03788590e9235dc43848e786ea072449048d1922e1d1c0088023003e00644e288d100fe35e4488872f02fe235c0e4891491af15f429085ef08e63242468c717121d21d60c182050f2e24822ffc513195d15267898f0d059e3c1a0bad245135903f643a8375124217fc47c81830e8e004431580230c3603f44e4872102de1c540b18175131503f61ba85ff10ea060c07e8747089a0044011841d2cee13cc0b687910a92157ca3b89d290eb03f443a82070ac2182a43ac0fd040e4c522ffd2ef01f91696397817d10dd155638a89b689e71134008802302da59dc2a344c98e2a26aa1bac797030503f60c180fd0f2e24d207ec0fd12621134afa81830e8e59da07ec0fd040b179c94c91f081fb240c0c188d9125a03f4297892b039316542268011089e00640e440fd889a0044227801901fa24ac2ca81c9a72e488c250820f041a025207ec50b08e61b4425685dd01fa059c49440fd89924ad407e4183889a004431580230c36060c10281c906ea240c96e80bf125a24ac76d893108aa24a40b987290e36059c842437586ea07240c188d91cda249c0e184f325ba02fc4de85a5136611ccb0e8a6911c113ce0bb817f1296268a1bac1c9030615541ba85e50c56186c394949886eb060c2aa84f312a621d400880190392083404b85e5004605bc2f3820511b216943bf85970bea189c311976d0bfe518c378825f0dfa57c43aa8374919f23a44674375802218ac011861b06d608e41ba8891128517fe008802302de189c315861b08121b3c965872906d61bfc4d393df0cee23bc48789831302261c938894289e707242aa8011003e179c43a80df0032081408a81830b7216dc3bf88d90bfe12e436984f311a22b7448445ff91b2189c30d88d70bfe3f5436780ef01e628ec46848d78c4e188c25c86f090eb072453481828d37083c9cb45ff889a3f5487990eb1e6e03bc26388d68b4b165c2268011089e00649c6820f041a169424f869b094116962d289c30a2626922d2c50f0a1623522aac18327520722279d2dd12f1079e0e181e6839307240c184f31cda274a279c1c9040a24d4490855511f213cc4c587812b0113ce0e4855511f2081449a892103861d940c188d9099e266c77789ad0b12262c2e793650f96272442a89c109e626e22aac1c9030624843b28205126a2364008801f00321554369897b0836518c25c84090412259c08a88db01ba03bc06087811dfd15562cf844d002218ac30d8019099e266c39c84192bb614d477794110b625da44a782392f1656f46bf44cf88221cc4ad39432840b08142678207003e006443a84b9022d133e20e877b0392248420e92ef040a236c008801f12ce037406084cf277215cc0e488db0306236443289ad0a264e22267c1c9040a236c49089670182004400f80dd03064bbc47c841d0046186c00c8117099e262c0b692cb02c23c34b078f1d069e1bcc19d8297129d133e4908e6d13a623e40088023131605b40b08554840b07240c188d90c4e188c10281cd25de10747368203252652dc47c89d3133625ec37886d3081e48841dc898a8393133c0fe81c88aab1e0478a41fd883a323a0e4c4cf0392060c0fe85552e8243322aac8d90306072426780bf136a07f473680bf0aaa16944d245558b0215544df887f1102220c94588550f9a2124afd80e901e617fc473897f121223b4a19978b083225d2473c41b2f160d1447194630556070c1fe96a711d517fe313861b0bfe106c1a282ab0d9e1bdc33b8697197601cc48289430386173a2ffc90911ce25c22aac581137a15544bc841b2f1623ccac4898310fe220494587cd11ce245a2d2c9b30ba61554483897683fb02fc4da88d90da207f449692c5125507f605f8937134a16044da85fd11b2189c31181fd0efe1bc420d978b198a245c47989830bfe21fc440928b0f9a239a0fec9bd03fa1cd43b585a4926f1b4405f89b511b2189c31185d3258a39b437889078836) (ReplayFast.packedGroup 6 0x37ac29687eb1c2a1eac11386690c9a38141218631048e367c09682d100fa2b4424086c72ccd091e70282231c360b4c17d8ad08487148c024846d0902385c099807c844f38842b285591c321d7c3a78afe843300140268dbd033209f401b80011bea321470d96dd0fd621043d582191b3e089c6d9805306be01d2113ce1b043a14942948063015600940248e151306385a10ccc851c36088c05e82df00f70bec07d404d800a148c0b881950a5205cc01f8d8104fa013470a864703a6367c019822d0fd61eac702812d043201f2002c387071236f471080051c3209fc0e98d9f0a521e6c3068e1500f636020e9c0452ee101ee6428e1b000a386424482df1389001632596f880030004002838106de383c1ea8e08800b099429182270fd61eac00286470c82191431d8e151c36388470c92b32ac2367c6c0803300aa091c03c8075090206646fd8dbc800b099411387eb0f5601ec70a803b03a6367c002839f1c1208842038eeb1b020154121823d04460c2a203c265044e36cc0008005073e38241ea8e0f0fca202c70282cf061a0d4a1afc1271c0900160e98d9f044e01ec70a803b0fd61eac3f187a304aa0004132823d044600146c080551b023854121830b9c0a0a546c08e150ac6156470b84a1090e04cc5144243823e01e410cc4871c2d001610c8e050616090c1208613000a015c1af8db31c120884775430b861a36cc4bc81ed1b8d086618082430482198402b8e1f067a36ca0e9c001044e1f8c3d1830b0fd2086416d882d0c1a36f40e984068c1b148c29497c08433383c10c8dc6879f1d1c1e742198c1a36f41ea8e09073e0862306c5230a5200fc76b430b844e01ec70a803b0fd61eac13285231b0201541238e6f00ea36f40ca8170848f04b4702407b80f6367c01982651c2e091c021804d1b0236f402a812f1cdd091e70b8d9f0fda21e43f587ab0b82148c2d982471c32197c33e8481281611a2123c5232ac211b46c0848100aa26e203dc7ed10f21fac3d582650a4601241238e192ac211b46c08481005a015403d8905032a3b046de42478a46012432f867d0cf612043a794131c41089e12382650a46089a000c265047a148c2b28567076a3bfc00087f10fca0c2c113c6470c82385470d92b31b3e089c1688e04861700043f887e50aca159c11e83b51dfe091ebce8027005a00dc6c08dbd1db6371a000c5650ace08f41da8eff1c220e84132852306161e8c3f1800126fe091c70c860d2f3a00ec0168e152ac23602000c2650a46000402a979d2f3e36043238e192ac2385277fc36f2e463822185ce110742099477f830b04853bfe70883a104ca184c7878e0906be001477f4f0f8aca159c11e83b52e453bfe120830b86163812775c03d0a4a14a405596aa9db7148c2948ed7835a05ba760c5230a525ae2754c5592c8d39fe198881a9cdf099c0168387033255d4bce43f388960fcc28f4ded890e130c515869914e1372e15e8fae9b6f0ae416087c91e1536466c88db71ec20b2c7bd4db785c20b348c64d919f0a465c16491e49af35ac4af082bf235135deb5891d899e333c416882d9057e4452678ccc51e9e0aec7b84cc585820b4c79e4caf85a20b646f64c91a55e599497d4c8b87124f8a642c6512df130d600c801f02252ce644e83d5134d2b7e2bd8c3495bb121cbfa4a81816a044a511cf9f15023e8a44ec89d1446470c814838920f90de61bc8eeb23fd2a062608f9c871f005400d811286f30de41c74a23913a470c1c083852061273e1cf959e938b131c47942178d4a0c6c10b49c38d4a0c6c0528217ab424adc10b49bd805226e60978078936f1cf494b49b5ac223dfa4d6cb39135a446c15f910a935b0b44162918a93574354645497f839a512a4bec96b12fe455c4be820f040e254a4bec0fd250225fc9c6879112f91ed619087b4934b17746c849a3805e55b24cfc0ab2f1123ce01d88f2833f162c0cf48598bbe21622ffc5890bfd26562e990bc92df144c4b745318afe14c24c3c58d2625260e31f97ac93030b44bb3497b81de5d52476c2c111d925e609f966e92ef15fcb7249758e0a5e424a9c45112a525c61798dca897702ec25d46b781761ada4aec5e912b925aeaef80fc92d30cb492d861f2af9259e6428a22813f0ee404f495f8bbe5c424adc3011b6d256606c96c692a75c4c07e494f8bd25ab24a5c5e52d152526025816c92871ff49a849378cd20a444b495c292631cdc33491ec925b185431087370d165d64394492b8bae42c2494c1c329fd094e12983b4922f00f4a0e49119602058c5c949098eda500a483d55d05fe03ea482c19900f523de41497e691e7191ca1e822a91e3012495984df29ca50e2477c33b23e923b618380a92b6d23ae16982d91e41239ebf288e911ce4232474c26d04d61d02232c5e908c9239e13b90a691c7450416c8f428faf1f5c4719253050a0a0c75448e38fae3a7c8af828722e11f5e3eb88e304da09bc76b48e38fae3adc13a91d68faf09ac13982711d8109a63eb82692ec209ac13991228faf1f5ca82827704fe45923ebd0fb21ee0a14880426984c609a43eb48db874a44a246cc6ad0c1d234630b8f329197408c783902f05b203ea0fbc21f0016007c05a81f691931c5c97848759e223c7c1b98f0e90e31904abd48598a1e58aa3a4cc530f26315a2bec37b1ed115565c787931725)))) (q (q (ReplayFast.packedGroup 6 0xe1c1b7904c9f3b446cab390229eff006c00680dc937f5a9c93389be9efb335c98c96ef0a2e3402708ce111ef93da68f582c7231d3d1e00595249e7b02bc2374ddd86e6377279bc1ad1c7700fc0b6429f853e0aec71d4f33830e286a471c8e322353cb616c91409e1f0afc8104eff8726413c15d903c9deb0594775c3c3204d3ba67749153057646ea774c2c129953b6e32c92cc9daf474c90f82d32275184e76b861320c53b5e1b7837120553b0614782349cdf115428b93f69c77387c1c390391c430b1c82c4e1fabce462a70dd04720720b4c8104e19a09e41cc160903c9c2f01242364ca5878a05842c58ca49c2b04cc09397249c233edc1698f468c2f102407d44438c2e1024221461781f6384420f861721d20ae46c995152c65384620f90991c2242dc15d90ca9c23107c84c861721d251bcaea8f2d05a2432a30bc41f28de432c01882b905a60b6484c8f2d015e0adc30b92cc9c1f0aac07d41f580de2f3a0e5c00d0129045e02c8119022e072c0fa97a29c171e5c5194c4d8806250a387d665125e1d6a1fbc3f10e1e0fda621c79318990beead482fb18850226104808903693826704827d0506448a704d1d704f244fa4a1c9432865316e5e98c5b049a318c6348c7102fe535a702c79316c137ee3b596de9beb08240469773052a193c14d485f8a02140c36880e910be1e0a6f5c41d03e922163db87bb25162214b2081e29bab1dac1fd4dc799e244948cb82c51f0936f615b86b703a217326d9c0ad08dd367e2b2945a9b0336046cf91cf06de449a6cfc38906e644626c0d1db22360df48e24cb3a7be11c43b04c51a4d62f8a4bfc43712fd313e05a8116979718ec140923c96cb17a43194b538b2215d2568c5e926e507c603081f0944f1e5c66a42f18caa0bc43e441c58582049c18388ed038a0d523b4c3c31f991bbe1dd8ab881ff1d9c3b486ef01fd2716a908cd4937343843ba90e493473ba43ba8ee49283087410f8340921b4f7c32c90da8a9f1f2c2a797c8920b00249e548798f2e2bfa416c161078642ca0fcd0c703f243123f6c79719f11fae3cb8c0c8fd31e5c53047e58b3e25b23cdc57926c9093e12783b48f33002c77a47278a225c6238cc79717211b661e281650e3241da275c4eb0a691b1e2b084eb2655196eb5d86f70c8b193432592fa8c270e1c896460d8db215622e0c20f088d16ce00680988ab3175c44b4529841e1122292c0570cbe0c3495344eb8c961d8225fc6592605129e18c83212301129617b8459a88203ea203c65524ed0f4e17c91f701f50f3e75c827523c50ec625793bf26e50d7e2cf8534861717441da42fb989a10445e54243843e149c292824285df379413b8e3a848f0f741d842438d5a4cfa113c5270a4a516210cc27b0541084e1d5815f8cde0ce412f40eb851a56ea067c5c32d1900961cf8c5a800300046ea8025125e03ac0008dd50426388470c8e0b0e9e381414285590aca1d7c0af8d9f019e38542e085b30caa386c27582d9098e31b41178cb281d700046ea80eb004a084c7108e191c161d3c2ac85650ebe057c6cf80cf1c2a01042e085b3259608e4178828d1c3613ac10c84c71c120dcc68342138a4e148c2b285590cb21d84393415f80023754012804101d60bbc9858e21019e385470c85230aca15640e98dbd1c161d7c296838b0e9e344a067c0011baa03ac32d815f0a4600046ea940101d617042d984e905e24cd2012ce0b1b0203ac0008dd50ace15641218dbd037606641098e19044e367c02382ef019e00949858af507163882113c213000237542ac85230ac6089c7028d81025a084c70c80011baa090c6de81990ab2159c0dd82830ac6385425289a30912131c57a8e1b071632147104227894e4ab2109cd81000237541218dbd033215642b381bb1c0a0a0c1098d9f044e0a3c6cf80eb000237542e085b3046a28f41788e1509d6386c2638ac48487148c294804b02e5089e6fa805500523814096828301d6066403a87a5043238241b88e4e8433149c29485650ace5cac1b542138002375432780eb02bf011c17792ca82bb101407d40eb8a52149c2e185c507f20dac20c83f6819f158c2ac84a68143197cbb1404d80864afa01bc30f2d9d00060008e0a804b122c70b400580a6049c03c4001800a00046fa85230aca15640268dbd043236040af8e0504ee089c70c80251c421d7c3a78d1302c62e42012c04d1b7a00dc0af8dc71c0a09dc0028223000237d410c8d81044e3864bcf87eb10821f8c31d80cf032a017410e82130b8214942918529190a386c1698243007a3bac0a2802527da36cc5b280a10902034c075965108b23852075c16302ba27ec9db8b8d01d624343cc4243990a01ea113c523052231440b18b5282bf08646c0804d1b7a00dc00280011bea149c2918e0504ee057c14895612b86314470a839b0c8e14b41168e210fd2192c41383cf0e4d057e0268e0504ee36f401b80051c325e7c3f488271c321d441e940cf809a36f401b8e0504ee001470c979f0fc600046fa82191b02017410e82230426170429285230a5225046288243190a386c16984bf05f6033c01e8eeb144e009404c8db316a602849db815f044e313a121ce190aca1564710875f0e9e3152113c0eb0f3108660268dbd000a00046fa821d0a4e149429185670ab201ac13e819903762b0457d82191c42) (q (ReplayFast.packedGroup 6 0x1836238875a8677106ca31978b07fa102412681db018203ea0cecbad033a0cec5df8795252a2f0219dce6d0f262f020cecd5d175a06740b8879306764a54681433b9876080c126842f031e10642eb839b0e7239b41da8d1502c2100c3068ced08720cb419d8c7b078620b4836903d20ea071c35288028c1b39b439c80e910ca51f46a684090c1a0d2c66043118c2a52743ad419d975a357494a819d04931e4c681419d82e24a542c2819d0f2630b468a94631f9a10241e1824918f5067639c85850f2630b46768d1510ca05e40e18fcd2b0205842e78d4d07861f2c3e787cd18f64a2c3e288810d2e4e940ce93190622122c82b4d5d975a4a543c98b2e9a2703449a94bad975a1e4c6348203049a10740e68d13279e58cca3785730dce4ee4bc6957112fe37546adc4092efd344e0b88b2f1a662f0468a8403211a5a043e187c50f9a220c0ea931902620304660840920a131a66348e6d2c661ba46ad879719d7344c6988bbf18565b5c6754d5b8f2e2cb26a9d3090ae933769848864975b33743c9817125822eb269dc0c103a934862068cea9a071e5c6b94cdd8f261814634cb2f1a6630b45e08d150b0a070c4b24c1d82e22eb65978d3317822b3c68a409f8e62104404f975a884b2eb46af84250f26356a5d6c4251ab639b43cb8d5c96371dac6cf4425884a30749f082071abe1e449c68d5c884b10945f28b1a884b31a4126820f02f217cc2239397081634ec2c48cdd1aba1e446af9281084a2eb46a98d21286211cc1e0872f1b9d33766348a69049931a68dd8d532502357c5d68c6919ba104cac08d02a3871a5c6594c69a376354c9408d5f238634ec3c88d5d275216d45d681c300de1624a408b6301d21a5c9288c690786340a8e1d1bb1aa64a046af876528362eb436884cf1a421e447778d5ca37703bc5d681c3274a1f643e685cf1a05123e289848e9b3f07342fd8437279e367c7644c9182d602224a3d503192258ecb7046338bce18ca466c8cd128e14744a6408b9926022c0a480412abd022e10d8c93011605228dcc2690fae0104b2b51b580825cd281ac0472ef110ce21986eb29cd0ea61d49034a33341b489d837b23f1454608084af22b543c682791db06fe47120e4c203039143be87790f1059e0b447d950f1aa9e47a2877d151224e0b547a942c3a5ce43c416190eea1e343c48a451978f0e1d1638287449917463c88c82d31915463e1b783732a553c3e7838f0f204544667a0911905b244ca14fc29f221145d61049408a2e35474a8d5163a2b2458c884429f9c3e0dc414f516d935a45b46c04e2d9c5a56e40a3516d86de0dcc7e9516586e2387a8b1c3731c3d028618692c90141456e004801301c9455e0a284488c6f3ae41618eaa8a4b18dc3a58524a28b3f7c88e8307221944fe75c905103324742896d1b7062a3faa85fcf0d1cae06647bc43f987f2172485f823a8cf300bc33c512388a242fa88bceaf236e445601b915ca20339747d880371eb943ce85e8340a1e34b9c15e9120a1df46c415d91e08a03425c85a82bb21910b7622784510a0203f2165d1f705ba0b2c15e82d722290b2e89282cb220d0b768fb93e705ba585a876cd9101f543ae87590ed1ef20b5c7d150ed85c20b548ec50eba3a23e6416c9218a1d3113c22890e701f9428e05790a2a1cf1404ab986eb0d6e140a872d7af0881435637b8839052d434e199844089ef05e44bb886308824a2c27b4adf8bb22b7a867d0cf2272469c15d91d0a19f433c8c582cf2215433e16182bd2235433637d86630dfd432e87a90f7057a43f2862d0c522ba0aec8b050c5859e0b0c8ad50c180ae03d635280f4a17f113c28180fc994b0ffc6758cdd15da031c65250bd8dd603f4aeb50bb99d2104c6b850b7803a550a7bac51712553d7e98f8e631f660afc8dc4e6385aa0af47ba4e539ca609bc1368e629ca7394c1438f5e9ee3395c7ab82751f05372e7b88dcb209d3dc6b2d8dcb9b960e0c1b891c69b9741441b6904c9b23364485b8f71057e372a7b8d0b7236a0b547b850b785ae0b641608f66a167006c00680e4853f386c14f8e419c82408a858c30d22b942be1c590a09fa326ac07d4e1f9fa2387a0d8c1b12ee2554a856c015001205ca855d09d015e23aa0eec1670bba077499850a7a38a44a416991fc9c3f387c88d4f69808a011c4d34ee99dd23da284fc2332da2022284ec031213e427486950a3807a039284fc031217d427615d909e91d74274475909f05a23cd284ed0912db63c92678c3bd2aa932366788c8c99f333dc67d879519f1426e02095cf26161d6a84cc2bf209a41741b9904ea11b059c0b08b2ea0fb0b648c45063a0c640f48d5837f2335418e831904b06e24692831c38b06e640ea815d1991eea0b648e05011a0220afc1669058a0233c341608f1a9af358f46bbcd791aed3fce52092fa9fcf1ce499583b49fab03145c54dc7807a105a646cdc7058f0b1c16f8c8c858f3cfc1638f609ed33da488f4fd1abd23f427e9cf53057e445a7e8d10b05824502720ce1b058240ba711cfd11c46367242bc2d32aca592c42b4e3585a63e541b78fa29c47388c1698e3506de3902711ce2706de388a7e8d5d11fa237bc16c8dda9fa30dbc16f8e349f831c4c29a46658cca1a72775c1611dd53e7e7cf8f4304f2396a7cfc277050639427cecf9d1f3e413c1bd91c49f3f) (ReplayFast.packedGroup 6 0x2fbc1288ce48c1b143c28c8d428c032fbc1ca8ce48be70634212809f041e0934061850d01c6001c2f9928112a6110430681710cae165c300963f2c3e470c9e982332cd242fc7308f9f06961464622460d831a109404f820f049a030c28685e107fa475c0e181db0f964a2c9d280ed194a33422f9c09f041e143407e81190be6180604f8597031a083c0718425049a030c32b93a90b6e16e49a091c32cd2027472b8e4b025639822f9c44101fa001c0c6809f041e038c212824d0186143439285f30ed60ebc6c996330c0233ac2dc93411bf61834379864d0d225954511460d8dfe54545f445f3813e083c126818d0be61092300c09f1b26157c49e450d89720634212850d049a030c20d809f28de18043758b63283618349d486970b6e16e4b34809d147608a407185191cbe39943c08d4c8c1b106c22086eb0df62d8c324850d049a063421280c3083651bc2f083fd0812475c36781c30566076c1a287cb01d24a2c9d246018a1a09340c684250186106c04f946f0b0618342db85b90c024d0451d80e3000e1dcc07e824d084a195c8e19669013a395c114834f0a1e31c23b9c5ed0882063421283fd1f9e475a357c40928c5183604f841b08824ea40c6842528de143412685f38b060ff48eb8fcf0bdb1e446b445c180125f4a2c1c5e1185a35ac0e1850f0aa23f3c3b981e48a1b106c2e0809e83cb030c2f084ad27e60792151c24d01de3f3c9d983fd10ba11043f09748833b4d54bea8e8482f70a8ca9c409f813e357c5de409f813e3574595413d878605ea04fc18d084a17ac09e809f163607f412680c30a365e6444188890f8a1efc0ce8d732d0234520cec249085e3bbc07496f31b9d027e09e8585031a10942f0850d033a39b46cf8d73038631a404f8d14833b16144e58249198251bc0bc8d0312561e5c0ce450d827a16140c68425083234c494a8eef1b3e11046e78d150386102428b81610bda03ea09ec18d0bd610942868b1b1ae21e446b781fd049a030c09e8d2f02fa34440b08403077207543e787c51486066c6a4806b00da1a5463b829d28024f0209eceef1a9251f42c4851900de04f2286cc290b0634bc6888ca92b0235bc208850c8b0730a44e492951ae21e446b78eef1a9216248fb450d9cda35c2118cc2d1a665bac67641a1801200f4423419d939a145c2868d4b0d5e35a20c6c4bd033a0634a1a8bbd286a4bbc61481c3034235bc7368d710bc65ef46978231097234442c1824d28661f643e694ff2f0203ea2c1d43519d234bc2cf896d1392271c71680fb09621a5c63b8259076e5dd2258c60d23d908c6a1a92ef1852070c0d08d6f1cda35c4bde8d2f08221d942f1820926fa133c12687d90da21f34a7f88a101f506864e484b10342359c6a485830f2235c494a8d932c6651bc697872d0da233a40bf84fb081a4fc20c6c18d294612f40ce818d177a2cac1188c29187634bc0b88acf1a2108c61188d6f1cda35c46889581217610443de8d2e8463272425881a11ace35243c88d71258217cc614418d831a30ac25e819d139208c2615d2dd26f249642af8d931c2d08c60c684bd033a35240d08d6f0d2a08c443288138eb61ccc39441a1938e1e446b8841f1b2637ec2af856f08be5bc20c6cf31031a081c96e8c2a831b12f40ce8f311852107422084bd033a3cc461481a1102633a483a8203049a01bc20e89c9138e41b420481711a2203ec0b080c106963c3473a803d122e0632798c1a103c23cc410791f49e63068425e819d177a2cac2c484b11ade39b44e491f689631e44ba58d708343068496e81a1040e12c4615cc2b0f2230b42e3cf311b2512c60d0820f049a12c459692590b8e157c6c944b182f20684107824d0bce120492c855f1b26171c2588bbf1ad203ec0e185e3273e24a20d0c0fd097a06746b384bd033a2cac2c48bbd23f230a420e8203049a01bc289916f1ae21e446b78441027b0ff42048d1101f60584060813d03aa0d2c1a787cf19d231dc3e28439034234ba8b7c41d1cda4a546c996331ade34bc2b986d1276a4ee43e080e922dd47e625e819d177a2cac2c485f31ae21e446b791f78386271c68895811f9a25941e190bb1a5e31dc34b9621196517ce0bc85891b2658cc39686d128de33a427d898e8b5305e42c485f308e616a28fad2590aba4de42f384af0e5647c692f86eb2c3e502ca0e86cd0f71385e6a687911a95171e3c88b2f091e35aa258c6cd219a1bec3dc85c70b9212bc2588a3b0de11ee637f84e31c2e13a209ec1d50f7204f2210c4211435475e61691bb8f2230aa83acb2b040e2ad2836cbbd040e2d1a716c0d9029e1b3490195610dfd375609690c69b9f1e4c6a64d9f8f2630b26b9c7931a6534563c98d1493971e5c4e5419d833a357e3c98bc11cda1e5c5df4bad8d865ed251ec0932f9d25ee9018a3d12b1142628480fc833b10940ce8bad12f634c694a8248975b5ef44bdd2ef175a09243b59633265a1b443738cc11a06110c104824d12f634863cb8d689a071e5c6908d3099831e5c6154bada5de175c73687931a6630b40bf8cc1175a3452660ce6d25de30b40e1841b06765e2c3e5824d251651140f197051ad52eb620181c31a6605fc2eb8ced2dd610343ec928b037e1f3443f815b03b602f45d6824d1252225c07d8d4d0d9a219a5d6cced1a660824a048e2d2a4e31ea401c69510ca))) (q (ReplayFast.packedGroup 6 0x1ce43334a058c422812567c0b517b91e7e39b879e958f0c34bd845a58b16169251ec4031af528ee1388e4e8a6f196429b4a37843a4c1a511c6511e0900e62e48038941f142c56949f78e8e2ffa4b1c51312c524a62f1892885ff17942c682ff05f202bcb5249dfa4f6575cb4e49cdae761f024e5c1d1096630e24e4d335248d040e6738bf301e2309a07bc1030ee603da0bdc6d302f50abe3ce94ba81cf1b7415780e6938f56b406b915104751e76259879d08ba05a4043464d8c3618ac32646ed984e11cc60b4509889e114428440ff81fe1bb24d4d27b02aa18c2319c23b11611436286823b0c65246607e85f7123124ae2c8871f2e7d1f4e85e87d2923b1644526491b82d61192488c32f0de12436bc6924a89ff089479f406580ca13fc62748b18a4625742f488a1a4f64eb2447c6dd2f1d221628b971890bb337c691823f18d5118623085468ee7087410f833e89531774254443b8a3215ec21d43a78a320e9a07cc0fd01f11ae6375872a848f0f5c12346738e6e1ccc3b1465da84a5bfc23345ed818617b232bc56f1479193685e845116d203f2306c4c722f118160638a7880fb1a04a5f807c8c031e0478e45f38a3201c4a9c45ed98a207522d4d2dd0cad160e11f8e252726457a0dec185010206f22a8c73929190ec62f383b08a1b043cb5444cb8aea19ccbdd44b182ce2442254c88f17c5046e39885f1286605fc08d44798c2a1a4486d44778bce4dca21bc5dd264239ec2984395856e002c11b433b9fe24bfc8c643199f8a40e418c9032854710dc0e683fa83cb143c0f24275a14a434413a8e8080ef3b4490c9213242a01dc7fd425185f240d417e424985f259ec17e407b991a01ea059c65d016508c657c8af511622bda0d4d303280d06768e891dd074245820c6d77719ed02de2f580b682f703c4bee413784c64522073c4b50d7100960738025026e39b45e0879305c62ef209bc0e7004a2efc3cb8bbd041a538401240e7826e039c01292ef02f639b46cf417b826e00949778cc101cd04e6b1680ed110904de07381c3004a4bbc0c684250bc205ec0ce8e6d0b3e35cc124824d0186146c68a81a9026e0e54a31833b1ad610243e887cd01f62144440895f112e12acb018dce826f146c0618d73038608c467683950fba03b420685cb1ad61eec09c81370b020d340358dcf2a1631ea124ce6d02f635cc0e182090892111c1fe8409081603ec9be87fd2d4d067601280e702f60924a3796331a061b443738443041209349eb8d2082f75ef469840e7804a2f9401292ef031a109461481c302f60934688840326a21f2c94580e71a5e250cb75940c82f700944e389c9041234440738d2f02f6167c22484b9081233a465e84b1238608d463b83b7069232aa0bdd74d17bd039ebde929517bd027e20d978a804b027c0268025153e2d1c0bc817b049a06745bf8251178251543ed87c50f222efc073809f031a195a073c025153e05e4073425181da027c012818d084a0ebcb19928117321b445da9457095a143c9e3419d804a05ec126809f031a1094a37841b1782067430185b50b6e16e4b018a3b176a2db4071850f10b203144268fb50f024fba0cec025013e51bc5e0817b049a06342128ba30a3206743c88bbe833b093454f8ba300de165c2d48bb516c65d14114417b813e00941078a690c0a529c5df40e7813e165c1268025153e246c48e818d084a2e8c037851908f2470c5ad809d04a23afa012c09f009a0634212809f004a2ad4073824d038605ec0ce8e6d1dde2cbc57d8c4d160d06760128b2d033a107c4fb419d804a2cb404f8ab5031a1094073824d033a2bb40768791165e0ebc9408b0702322c8c206850f2011067604f8025156a05ec30185b501ce0934a3796030ee62cba0bdc18d084a027c01280e703862c441518b23033a2cb40bd840315f505ee0e18b1105462c8c9408b2f049a146406185e11286076c58387d10d1e1eec5639669013a05ea128c2771d29067694089f681cf083c5348605141d009604f8025009b10741038446804b013404f8025272e0634302938d049a109470b851900de0672026c09f004a013420c860514d2143467587911839013622380258a1a027c0c6820f0be6106402680250b2a180ca0d84750b6a140cb0f81df2c0e437434c926f28020a5a012c09f041e14344a985f3087a106420f824d031a109412884770b2e4ea44b685b70b7238bc8e1809d04b212a40128519182635344508c62804b3afc76a80e71d4e0d3401244a9988e336466d921d077a1d0223bc425049a030c25484771c2e277c28c8ebf1daa0d34b2a8c788953093421297d50952385c28c8f0113be03b48eb44a9ac3e4f4a23bc425049a030c42e8e170a3203342e0884684a3093403796691352385c2cb91c2809b17cc21e8419083e027c107824d0a1a0634212864d0c0209442ca84cb29a61a6425486ff009a1b1424f84770de1132e5e9839518e112a634c942309520a6a128c50d0be60634212841f013e083c1268583083219342a8806f04a2165c4b685ed09961a5c9ef8733121a1ca22f6c425049a18345e981c318b509462f68251237515462f08d4318261d940e185508c03027c107824d031a109407180070c02030c1a584051ef517ce3bd85f29143524468f464d80da160c326834d146e308ca488d2890bb398428c8e168c9b) (q (ReplayFast.packedGroup 6 0x434c1e94d73876247fc52291bb08921bfc96e85a9255e083404e90351b3e35cc4fa89fb078627628ddc3b123fe4b7452283d3120e02bc06f803d0b2e11044b6841d2376587c76a89f4a3ff29141d88e6d0b4e47741a695a4a3bb2e148ebc793170139961e983331af7106475f4a45908a0ec68eb86fb076229148fa820f0dfe4e5c7804a458762475c37d8d7b148a1ba48fc844108920ccc19e820d05fa1bfc0238f011daa4de4bd180de948b0ec4b14919723f20d345224d7b978647743748e65069a35ea1d8d1d70df60ec43748bc30892083c8fc8441067a1bfc1498ed48a531e4450543b1876258a42948bc2876358a41d891d70dfe0a4c6cf91f9941647de3c88a089b3f3c146cf43b1a3ae1bec7fa83b123ee14a473251f78892050437f828f1e590ec61d891f5ac522f0a1d8c6fb23ae3fd40238449040e1bfc9a286990d220a4c14791f5015604641d880dea3eb3cb476a89f8a3af58a48eb51dd96be1e5c5ae46458bd219128ebc3d30df6434c5e185290df6241c1e98bc30342465c05786b30dfe433437891bb01be4de42f3932524a946ee004803d04b621ea8cbcb5f0f222d820d0c3d321a60f4c4838529015e1acc0d086fea2df00f414a41a18cc61a6434886f1268a0ec422080df083206828a6c14510f509ee13d826304de452a13dd0fd04f645f2896d1b1060645ea876c12b21c73f941318fdea1a30ccc22250bb925a1d6a85aca530f26293a858ca790f2629f2852c9f10f2627b283ad47d1b6141b62cd896ca06748ac7ff948f22f1402628c92749ff717ecb714ff585ca5212751c6310a4e3a8a0fdd39b03f53f1662392e51d7d3ed633780ea9e5b3cb47f583031fc93cf696b84409e631e4c6b24f2d860e42c278ece6b060e3aba782c133025a3eaa780c6630c9e1a721bdcfdf1fea0dec7e34ed59a063b840958e6a9d7f0a5c33790da92231acc33789109d2b18ac85e8952988f311c14e418b83160eca742cb3b18f627e236ac6610da93a06395855d24b1169e2d38a069ccb2e043cb8b8280c3045403092c69cc329443cb8a4e9cbf00a403c4e4f9f620c3c7ae4e41a60621ca717c55d0abe19d4a29405b80b602540d584488c1b3d74306917e9c5b2ebc3c98bb29c4b2a843c98aa49c430c548c0830d200d2f0e5e18797298d386e05a833103e11e5653c8a7b0f2a29f2519ca33146a1e545184e17a30645e429690369b9f4d14a004d9f9cba04c40664d6b9ad639740918e6a9af728243cb8a069ae73e6476895f9025a280217ec2fd21d935c6ba98e5c950f5e945434d6b824e04b477e4d69813202742cf8ea29acf0a1c136917c80c3018408a4d5f84d63b426aec28322d535363c98c669a972b243c98acc9a933abc7738ea106060d4c40688090fe64aaca624d43a9922cc2699c037061e4b62698cd311dc60a0c90b4d31850e0a1476848ed9d5e3b944768e6a9a5f3b447fd9219038a469a694d12d06120c1c8034d23a3c609fc8e84d2184d644e243dc87b04f2098c7504d1fab363ffa18ac30f062a3f92360c6410d8221c2673c48919cd3456918914d026600b403c8481090e222c9164d138982477a681c133024e4002676c141089133ae10f927a99d343f48b082d322fd32563ba91e892cf0d4c7f844578c92087caea805d2b86115c01e823b12cd115e148972e819304ac186845706aa3254ab740a38052028cb9996870191339e0178639000a52fcace48f3898223ca672c65327d12eae5bd8bab01e62d0a66dc9ff08aa093266cc9f5151e01bc5ab4cc596f62df42858b78994b01b46524cc18b6a4e9a0fac1f5155e01c45534cbd949601cc51241f580da07d2655d4af154532960378c64940731ec50180f313f131ee07680ef16f92d1e5a18b4108aa2d1a63cc455142d31c65d98455175131a650580c517652ad65588ab508aa2aba631ca7b08aa29d262dd2a12f26139a628ce411c360aec7104c4d85a2425a623c03d27d931160638fae986b14f49704c2d8f22287a615c2d11e5930a6c028233009606d23fdce3f09950a2e3fd828a98471864bf848ab830222aa520c593266a29042314c1d86de3dda609c1572a2d034606888ab0302061468942af92360aba408c811274918ce48d863297ff30d433986fe97df14f44d44bdf87860ee462e4bdd88124ba25e9c1630bd92f2e204947c939b11cc2f8817d0e621d4c4e689648e7b1cf41b4936a84a71d0c1294bc1a3a22ef61689138849f1d0c1274bb5a1c60c6c85a4ba3845e11e25ccc143068d2dfe75c91e1090e477a2c3c28f0df113ee2c384fa820b03f4082912296db3ae40908ff08ff31a9402a866106361b5612287f90da92da6aa08fac91b32364055949505291816060860496b7038c2f495228967002c2594b2f960611545824b2d895e1bc2595c5dd0bc21092254c163095112ce259940a96472eb42714b1b82e258c24c3c785130d252e2c685e50312037c3cc894a94bb099c52e49f793ee4b7a588c2dd29d119ae33591968867044421942c7858e2c1e16c8cc495f70504a0e44eb8e7213aa47bd6d111ed28ee1b88a3a95db143c9f9464d889e1932032c33500c90a8e3b582a285d30ba479e4917805a2f2a46cc13f122d1b1e2b986c685d70bac46c45318bba14c24c1c02f1305260631d89809237164c48d46e18dc21b6c37380fd0c612b4e25e97d68ccf) (ReplayFast.packedGroup 6 0xd842209231083e04cc54340878cca0d8448383d3015e11042248087023e050437d86b306665ebc62582b9061a39ac7ef80db805a4e1a043c3610882241c1e980af010e1bec35983332f5e312c20f841d01b60c345438bb52c3e4002043cc8106c21124220890707a602bc1d880df0d3a1dd437d86630d660ccc20f841d08320fa454386f10422254c0998d032b5a48d4723838f1c362dac86b82f5010d1a7648383d3015e037415c80df097a32041b0844908820ec46c589a30c961bec33183331dc21a74064841f083a1064735874504223a54541859d1aa50d861e989070762479475c91d10882112464a91e5223a190401680550c9608b4308811f0282448c86686fb0d3a1acc1f384810d0e471c03c870106de1e943d183608c23190405780df01ba12f415c86c10c2229743f1c39f1a4108b6016804520a20e1c11687e3147634861f391c68cd745dc88e43cf85720372137c3cf04de09b477146658dfe1e1c332866b125e241c87e814507191e1e33591611aba3a82335cd5f22ee19ac137826b242e24bc89c466ba2ee46b488e46659a4246ec8f48ea10082380c6ff916122fe45ac142917d0cca1a546b48755243919968dd917f243a34848dd91e91d4245ac8b0828522fa11046ff8e030c9e010402d84490cca1bec24e84970aea1e1c3359489150e0d345544665813a06cc332521d8eea460a8f4d1bb1aba45828ddcd211abe46b4137826b125e485a8d6c92f2439357e8d6826d1abd46b675c827123a13486690916121fa09dc8b54d21a2ee348488e517784ca098c8e8516f90f6487c88e512b80aa397a854c6590eb531b6253885d98da21743c98c6f047e349a830c5910b364ab2814cee5098a3972622c6bf1889401e2ee857903aa49ac2994c43988631227fdc00f01bd3fae94a953a9f8b1d842cd809c9c5b45ec8d8831b2465354e7fd92e29a9b12bc94f4d459a9a3192671cce31a891e3e757878f1dcd12fe10d84be997b1a342cf8d52957f2afc65e89e09aab4a247ef4947928e3b9a6a2c48b1dbd338e24284871dc5337e28c851b18c92ed65da851b2b6631fa662cefd1fca400c4ce8fde922f197c48b428184fe44ac1b8902884ff0dbc1c3906084fb09f48a58e93051244e213ec28104fa09fc7714281a42e0a047684c6d99c61e4c66f4bb598de1e4463644c19f623d7418d8f66894f129c91884c11f5d12fe39a94070eb64bd433a84be96a706bc265499d8cbe18ec33d94d52af1245e31d8281272a245a4a3ceaf251239aa3c7c31b1d4117e62918b5286472ed4854431f86460c7c8c08317236d0c8e8d69227063645da067c0cf0bf259243c7855f27250c7e191831f22b91306261922c894f48a426284c11f51119e5438d3d0a3a358c3c88d6086eb1e5c4ce4273a2f63a840948fe484cf099c8c0915d06423f92133c267094e0c6c8034267a36e0c947f542499a8a34f428e85131aa9015e02b86fe834316344a3405780ae09248f283b10df647849a281a10dd21b9c4b5826725ba1a3434a945d08ce33141ba91df098224bc5d084871d71099e124805703424d148f2877523d2192c39087051b25068602b9345049247848f281a1271a4b7434686970d2a119c8ef84c11742121c75c8a69041a02720d0c6fb0492015c8f28e2d07a6241c88e81a104e60cbc19980af232e45842228267041a083c75c803d013a4de406f4e2da68a47847168f0126f2373c8ef84c11e7b2ec43c88bb29c5b1a6414992ad1d72477c2438ba90f222e9a139c6fb0492015c9a2866307a6241c0d086b30de209cc9bc85950d36497423a950884e7479486b8c9480af47d473682490df638b402b95a51e7a478c8e8844104e60ce48b04f3d8df638b48fa80571e7a09248f291ff0eae325202bcf3d23ea1bec716824923ca1a5c8f1863500ad3cf637d91bb1c5b092437d8fc522de569471691e31e7a47427dacb9f0f262e6a79ec273051245847da8eb89c5b45bc7e291f50492479437d86630d2a3cf48f091e51ef60bf426286b31c5a1bc4910cad109cd45be42291f49f8b47d412486fb223a3f14ad291d10882099420c8db122c13f1634b8e659cca110279ed67b19290dd634b911d22de4a548e38db123a245841b7837480af478c3a382611e7a434c220833d1fe24584b5180572ff1344e7e294491d7d11ae346869523c211ac689521f84ce3ae25b6cb6d1ef548768f1827323a1486637380fd0db62d3c6c9483da3a211043a88339107a458279ec28d1e7948560948ff09a7b34f43cb8d3ea2df0f9c1e9514d9d5e0c0c75050d1954a01bc5d44a45883a0842306c1b3035615d21d8c21b043e0f4a128d16f01bd09261d886fb0492291412886e914d2569437f86fb0c1a434c81a82fc8c1b0f4c86883d3120e0cbc8a6425184a239b41d8409b8026002c04d42518dfe0ec41248a6923ba2914ad2834901f609441d886950df6198c1248a69148a569490a86b31fea41d4378860d15a34abc56892ac8c1b139c71695f904d6183290ac3b1049229a452286fb120e39b4ad28441083236c48ab887a9ae71c743f3424987621bec5228d730492165c90a91ff84361bac07e86df08820ccc17e967b0eb647fc3ae5215a3761bea124c6fb1ae61ba452283b10b4e56941a780fb2376086c37580fd0dbe11042248333084e0924108875b269247fe3469308a377)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x110405781450109034e015829b00ee3a848bf91610056098414a84490882034c0a086fb1fca07148ae83331fe9034e01584410892011c348807722fe4584130819d22ba07147f280ab01be07b403b9161076200ac8bd86fb1d2a04cc19e8a8729b2206a05bc4bd098e4abc8bc4077805601dc483970b005657c403b890700565c2c015829b00ee241c015844101a6047c17e82610d121a640a480b506621beca7196292b221acc1f383eb07d20ae43788ad124060bd4253835b1a7a203440587f3254621f412080b71dca48c4243922c816f55bc12a845b0a561dd43928e49016d095676f9213139e4802120cfaf1cba3ea44c18faa81a700ac03b89072e1600acaf880d30dfd089e6b58b6c81a701dc483802b0882112417e869901a639fc910807705fa034c483802b0892110473f869905264abc1138d9f0df61b9c2538794844f1a6448392af05263ae47bd91df15ba4782069c02b00ee241c220864f05260ec40698d6b150e10a473092191c41034e1d889070c9e0a4c13091e51d723dec7f8805502422a1c3bf921923ce0c9435086d480ef00ac069970b005601dc06ac697052d034e01595f100ef01dc8ab80770dfe00f4015869105260f4c2248441015e02161e983b10df60f9c1f4841d1d2a084404281ad2d2d01de015829b00ee00ac06a804701a60364b6c40d381aa034c0cec0af05ca5252069c02b01aa1104224804700ee1a443448699097a09840ce82b901a6089c120844d08da1bec12a8523076238ac8f2918d06a63fc4336833d03da206c10886dd0b2618c46a9870519290d4e351888725362254ab742418572110422486fb048209561a9833d10361b9c5438aa9026609521a9c0db1daa2a1c5178e60848347948f091df231a18fc4c186a3107d06761a9802a80ef1bfc02b802b04c21a6444580d52ab21124220840b00ee047c104814104061bec17a80db1a5e0d6440688090fe64aac476805504820e8c0ce83b907762c7c58a8ab916620d862c08f74833b0e6c2f18361138a1b44375819c86c3345c1e08afc833b1e5c118819d18050d4e02396d880ef00ac06a9559008e1a64445826101c6037c15c80ab044e036c03b4335ac321e2203bc44908821074108819505ea340c03b8a872c5e28bc5288a470776292217ad60916fe34f212ac303236100de72792c91cba00dc7d842459a2a21c48a48983228d01e603c8e92845b479488e8eb923c2477c24388f2844f3ae47728eaf06060d4c406880910161fcc955887d11da56dc055800301be091425e956e83e348548f040d5852a00aa064c4892fe60d9203cc22b1dbd00ae37f802b00f224bc8ab890680f300ac03c86fb0d1a1a1434a83b1013a11240ff8e95019224bc06a40db9e5a5a8a06ac09d0b3e0ec448383d3007a1accac8809926123a8a064c4410b3e47fc19983d2810f0104b1d402b80561bfa03cc6652c520196ac5879705e900ae03c8e6d0cca01e437d802b22f63a848b0813300ca1a54064916b0e7e352c0cc903700965de203cc66500563a848bf916122f604cc032869d22d6112410496291a961dd40cc91832cca40da032d16122fe33a406d90fc805700ac736866500561bec03284410892035403c86850d2a021c17e86b3066610643788ad109ce31b2043ce1d02820b947968086833b066445340d580f20194346868507a61acc483873f0762015c224844102820ccc89193090c6239b46b98d4b18860094186816302e23f1a03cc06523ca3ae422080790e7e474406a8e6d1a9503560cc838f20a101e61e986b3120e02bc8f283332f5e03544ac8e6d083211ac42e40658762019403c819d1b3e39b4ac1419da06a019203cc6951d72478406490c900f21102064ca311452560c28886e7145901e68f08e291c561a3434a812f02523dec7f880ab067a19b40f6881b03e24eec1088e951979019603c83d30d66241c057868d0d0a0ec4224844106665644736841d0de2084474a879f0b3e4d24ac182271daa0194b0f8d5280f30f4c48391e51d72447432091d100f21102043c41b188501e611686108057032408f819d010e199402b825505fa1bec3318f010d66053c0a484812ae60cd415c835b101a203c3d4886108820824101962908160f9c20c8d4b0de2178c277836100aa397c03c8f991f1a00ac1cf88a717990d8606690290a3d0956064819d010e199470e82e50892050479686c08193067404386650192367c34e40c98df603240ce80870cca387417284410892095419e881b18961b9c1818a33026646c212aced51e5a28cc2148a248193067404386651dca3b4412a80cd06c20bf46b88d9f205228cc064844108921b9c73f8e6a86c3387415c82e51d5e1104181835310124aac476833d18950956773830f0cc2095417e8d712b320e841cf8edd07ce3b1212ace1d05720b946a4419d86c23ae402a91e5010e19948e886fb1e024784240870105fa3dec0a484c5137a55cc3d287a70572095443e956f2b3e1f8c0ce47018cca3874172844902825a8c360d46318950d8675c91e5010e199437d91e1088211241b08f7b025e1a767058a3086c347847808eb91c3a0b941b080ab067a07b40f8821124e60e3eb328c9486c33fc4b518129144a1ba451942f58f2231fa043c3d3120e19941b0808705ea11042248141200a1bec186833318950bd60438ee50cca) (ReplayFast.packedGroup 6 0x2c00980fb147e36a420c821f0c9218c41218449012e06cc0d681ab0c1a1c2c38284950bd2136c5438bc3004a0304191426f864628e4b058e17073e2ef2128c0030132005c17a82a9066202d40a5820905ea000c00b82a901320cc405a814b040602ec00d800b0026087c16e826f01f609446d486ad01361a5424b849d09361a1c4a780652f4200940b783390aea1c14877960b1c2e14b4135906a867351f40c943318d5a5ebc0d28b9908890bd600180fb0132005c3568dc705ea1a5483490e485eb01945438bc30182098a137c0030c921e8400b42639ef63d741318f4484a3379471482d11b4d026617a826f0006192400b86ad043e1a5c34282dd261218c404c82ed014a560c39f81492b4a352c00b84411ae60cc401281711886058c12890508133005c13782f500061ab404c82a9066b052405a90e48133005c00186972b060264220426f852a09ba052c0a5066a47847828ee0866b04bc0988eb88553575451f959302820d1a137c2f500c902967bd8f051cb902663568a3f2f5e02d41134037a3da576404b40178dfa005c49780a5002e086c1378003002e0294af889710552047c39f809905720cd401b821722c246348f38eb913863dea19ac017014a57c400182a90e7e0b7410d811f013219ccb2b804b0d0a1d8c15c87871ae6352cad2802502c640dc83d8e791a664142199d0132b090266af889710caa03ec11b804b0f0e352c04c913e8553000c00b80a52be225c413987872b0509be16e97b7097d092634b90fe842f09bc10b9160842b477c26191e0806f085c10a8036842f09bc6b38ea0814b58cc05286fc842b0d6c6a4880d0fe6085c8c091b7246e0c0c10a40a585520924001801719da384c05243239e263ea42968fb2814b047c3c380650d32029404c80fb1a920d6c366880d255e1fcc3d49101042e4604917912b090e48ca10bcdb92229026604c8359101a1fcc88082bf222d02963c3811f22c246348f383391d723dec05295a1042e1fdc15c87ab22564cd45bf42a985521bf218fca8705df03045e142a9802e0aa4543892f04e7367c13942a98006005c1798047283a0922139ceb91ef604bc8f040998672130415f8272806f3dec01b8f5c802f005c25280992b1e1122139d15d061e46da128d037061e41ea124c0db06862aa2054d5070531026600b80d50152000c00b84a501321b0c36486cd0dfa0b741774099802e0a5c13980a9063e005c25282610d321104128842b1cc225e404c943f049109ce054831f0006005c3bf84a504c20a6420382dd04e602ac07186c5055109ce06d8e6104e63b548c691e70ff23ae218fc42906810bbeaa8826685533fec133cb4f066902a600b80d5002e02a42528aa904a3036c18f841d12f20a52054c4a5002e000c1a180a90d9a2362054c017094a0d0c05582508133099c8bd91b124664004352959b01521fc43ff82a8802f58cc04c8017094a0bbc1918c4285df129467683428133129400b800305de0d4c1b286cb071e0ccc716896b127e5edc04c438f80061b3462180db063e0ce4264838d83da1704b304365802e1294177835301f60d9419982c286cb310c07d83390696560a1a9c69d1896019406d831f067202ac215966b0f1e04cc71642ef88360d0208ac6512f65026649f8c431c5e226202fd57f1e55016e3c08a88802f129417a8017028a0e3484b4017800609ec16e82f5094a00f4adf805b022a1a5419d9069013a02642cf801700be037417786730ae9045625282f504f6045401e835301565814a6e96fb01bd0d4e25282f504f6045409b80db1cc243b419d411586860d0421395c50156581408a849d092e5beca84433b8cd64582191c0db02820c8a19cd161231a0c6c8f34333a80e1d9c37e82dd0d2a23344154137a3c204dc8bd427b84f64584aa491e285eb45bc43d916084cb46048a78265243503ae0a080ea85cb1c14b1140cf868a033a156d1e7231a3fc48f084f10f690a26aca8448848b3facb1942419a520cea116d5d9188d071e8f6821081d7018c0f6966081b334c48f191d105123ae203ccd232239000e00186fb0cde071c03c82fd120e0cbc07582ad11de052203cc1c70df6000c12082ad29160f4c38180d905720cbc130811f0cde11242208e65028a1064445825f045a01441ad880d253a4a8c3d4824500f1071e0e386fe8527106441c42559fe2478c8e880ed0ea25e1c617424180061bec337946328fa09620f8c3390881071e0e380030df60a3c0f8832f20e907c617e81c700060a3c81a41c780061bec48383d3065e19bc22096290832244412f8d4d0b8107163fd82ef1c51032e88e8eb923be032c402419d9d723fc48e891df23c61d4433c40d3a61247b2065d1df0912478a05bcf1d1d71029e76a81f11d710216327828f046e0024025848d2b8d01deb9785090cd208749818dfb10e60cac6f340758cde5dac5b34057a5ca24c412f402b80126002001c6ff00061a5c015400380ee45fc8b0802b04c2021417e89071eba0b64001917d0c6a015c8b58acf0ea23f94ad7880d1016320c43e86810cf6120405b956e80af01dc01580850536000e8bf91611eba0b644838dfd1c02015c13082931d4245ac096835b101a202c3d487af00064c8c8bd40038052032c00181c7014e178c3b880750b5e06643ea81d8810b034c37f803d00560a4c34883d30892)) (q (ReplayFast.packedGroup 6 0xbb4156835710124aac4a38279012100ee016801700b236c4b178003008600b400b866f00b256ec379825b00d223c4028897104fa575408f9285188600ec15c91508133187c36740438086005c22086fd126e052204bc6ad05ce19541ca4043805a005c337814900ba360cadd402d8086005cad580430dfa000c00b828f0132025c07d804304c2047c2208a3f04820b0c06584bd09be028405491e7223a3fc475c8b7f005a191c27883f281530d64052880d005e121c95187a90896001405440cb802e000c2208a3f04821a5c334915b28c6097c2188aa88153191c7ef40a59d5e0aec74940a1a28e098c8ef40998086005cad58148812f010c00b95ab00061b1436580432246005c10e814905e60bb414e82670d2e090455483010d9a0ae4130811f08820cac0a482f305121a64445809706aa259c15680531d71025e4068809253a4aac048822b245e3ffc94491ae8123453c6aa910c81172c043c98afc80774514af2803b0196191c1504083a0060c1c8d9404380b2000c37980170882010c14982e71af5010e00b80030de6010c14484a480b307c400b4043851a324c0a44037822a06a201ac55d0ade4eba00bd629002d00ce04e90dd0b36010c24f4017802e000c3798097011600ccaf88297117e1d6c02082e7125a00d4048808322461d8c383870907f100d600186f3052e57c40208441117e112401a8059067a07b45ff8036806b000c22088bf0892448c339841d038d00ce0458003002e1bcc0198035012311240a1829a806b000c00b8097011600cc01a86cd150e0244173844908820cf4554809904de04c4896409983da2a1c0528f7b0422024cbfb816e8123000c00b82f5011500d636686f305e602a2019c08b04c2000c04b86cd0572005c37980d302462a1c04c814901225fdc01982e701b62aa4050835b20662034404880b19061ebc01a90031fca400432f8639090a19f201ac0352eca130c8d8888722f502867f891e3231a477c31c883c806700cc1ad9033101a4a7411590fd229602847ef4123842a06cc12840d38116000c04b80170de60bcc14b408b8006025c36580170de6022c069873f024603a46a5813f088a1d242058bdd2b0a5c84ad2413f840656942f19585274a070c3ec87cd03b205843a440d38006005c04b80d301161b2c37981232b06029456791b50949048e13d8217008208e2069c08b0006025c15c80170de625c4176827b00ca1d1c069811f027e0504222833d1886048c8a682a9060643f414c917c855344348d982998c7600b41504123a2c244748f189171d71034e00180970d9a022c0698449071a1102069c01701160cf4220408b8006025c36580170de6448c06982f305ce08e4005800d0082022c10b82272b05034e00180970572005c379827b00ca1d1c14c82f7198a048c04c80d305560d6c621880d061a4a7487e898122f9048e13d8cc50246085214cc01700061bcc13d8314817725543c9894c812f000c14c8097008258f204ccf7b1eba02647d6409b950e2aa41a58254812f000c00b86f3052e000c00b80fb05525104ab99123043e1bcc13d82990d4e019404b873f2b4a02ec364930921a60adc432809a817709ec07d86cf0356194406380ba812f005c00186f304f6019407d82a9288255cc891821f05321a9cac183310d924c2404b91ed034a5ebc04e86e5217a111493d94f30b360fd2198c27b01f61b3c0d58651018a02ea154c2a90006005c17ac6f3052d0aa600180170d4e1bcc14c827b05521b2407d806505ea05142228a3f0a010bd601e9551012e0372154c6cf052e19443ad80648533000c00b86f30536000ca8c8003002e1bcc10b80fb05320aa4a2080a52ae60524ac142a9802e000c3798299042e03ec15484df09460bd400180170de60a6410b8315a8c6310caea80da85eb55cc88982c319c63512154c003002e1a9c36786f30532085c08a806484df3d741818f66817709ec05d8f4c84cb164438e875884c70aec8d74215842a3bf200bd633002d09467f8812523c1048e09180d2842b3dec0958faa817702ec87741378026526a069c27b22c244744ce91e281773dec7ae85251df9005e00b86fc8133028477e4097803e034cbd14017802e025c001839105ce1ab464980a501320cd454340998d2e555a04bc099002e000c04b82b905da1b34aad813704c21a5c34c8acf0176094408f80331c420d5c406929d0fe6085411590fd229e566c7ef4215a2f2347c9174033a23a08547f891df006608ac3d8976484a32a1c0b781b38262048c800416f842a119c8f0413782de1cfc00b821f00061ab416e86490132025c15c82ed0d9a556c0b781b30d0a18c4984811f002e2b3c22484411ae602ec101840b004a04dc6a583332b4906ce08f801700ca098c09bc1372f42130c01a8acf04ca0cec18a835710161ebcbb290e282df026400180970d9a556c00b82ed05722b3c05d816f2b06569406181ab98de1e4c635416f826e5e84261833b026242c205dcf7b1f623d741318ac71df902e63cb8d62812f000c16e80990c92005c356821f01f6094434b86890d322b3c2248441048618c451f97af083236a4009800b003602ec05c8b1108fe025c04682030d9e064c0d585750e161c1438685e909b643bc1bc802502de09bc67c41ab81f636a410f85a10bd230e204bc0030d5a1104bd780b90176) (q (ReplayFast.packedGroup 6 0x17410b8226845b1df443593d8845729ec4f78a61191209342ec876515c1089e5048b9117621a6c10793d1174e2efc39297c708aa1c6c551817102ca085210bc0530a524f440298529041e1a6c02e80250e4a1e4463896712f8e05c455296cd042b4214a0b93b1029d014e9a280528427123c5d440538812014c11380c3042e08340128213023e017410a4227842e5e542dc820d00a60094109805d1a0e4e5c69f857b251e37ac60f421780a6017410982170812089c0618025023e085607180fb272e1afc10a421780a6017410982270186009408f83fd040e085c392817104562bfc38d81671e3d08ae392816303aa3c7c78687cb13ee4a2c07581272749089e3928171004a2c7c68388c902c615fc947901d040e307a029cbe500a508563928f391e6a1c6cb49942d19fd014e02e805304260ff40128bc717622a8c3b28b910e364f6477888b30efa1afc2048b7084272f94109811f00ba085401280c30f221c54392817109623c7c10bc40901c5085601287910e4a02da109c21300ba109408f83fd0f222c8409f8c990c2d084e02e8f3c83e3070c4a141ed8e72061c1d9417b82f64f14189405da86a4ef402e41e788e616920e2ca1315aa285202ed2dd00b902660be83b91d6501762f3805d0c12081c92c855d24be4d142f38609095e4de435c87b92c3e1b3457d940a80bb026402e81c515fe528c92c82070aee163455c928f004907169a281c526f252c4012805d013206a43c88abb251e2c020efc7911651071e3c88b1683672b6460b8c2700f21bb46068589148617bc1dc87c11b0e21ba02ed4a3036601720e2d4a3036710f492c855f279103ae0e18179019501769a280eb013201740ce81a9840e528a0cec02507fa287c644837680bb026401280eb02c64de41fe94a3040e01749ec886d0faa228c0ea81c3018210245f340eb813203ac9a280250e4a05c436c87911a1d04fe0b1813e81d74d1407594a302df00941fe82070f2232c451040eba6f20ff4a5192590b1a00940b1816f01d601bc2898453033a1f3c0ea80bd0182139c3668006833b058c2c588490f8a3bc49a6819b0e9e25da0b7c0250e4a05c436c9496827f07543e78ef11879026604c813f0b8e2a9209fc7911545026604c8a0926f22e9c03794a324b2081c2c68b4b004a05e49ed8b9081eb258c5a64099a6f2528c92c8207087a157c2c680f5279214a404c87911775026609f8791013104fe61f8791169903d601282071682176c38a8179195a2e22075c47300de144c65040538bb6014a06dcda3058a376206ccd791359034e42d817a819f15fc0b1881703a9032e2bf88a302c6205a05bcb93154a02a60b886d8814f03a40e181e703c6102ca32409b967a0eec59f409997260f1455240979d063754794409382f2070c2ee816325f24c8203ccc1700de287a03bc715084901765308c0319fe17fc68640538bbe109201dc12b0262392a016c12f1df1005e02980f48007005c001803b11de018c01695b50df9010e2e988848077005c001802d0076010c016800328fa0a9a02bc7931aa1010e00b8003051e010c220403b851a00ea021c6fd0832077a01dc441159e112407584a4805b005c00183370881000e00b803b008601dcadd866f00ba56d4adc802d000610c402b8aa900ca2a1c120834d012e01e202bd5bb0ce20174ada80571f8901de01d801705221bf403b8003002e00ec1488043051a3afc02e802d088258bc22483ed04262aa4543809b04aa048c07d95d50d9a084404981ad0132119c095851b0a320dec67e4099a3620c1c8004077a246005c01d829100860a3475f866f043a4f7c526842306d2019e20c96528077029c001802d008601dc03380a90076005c04c8e6081532aa40548a868133091412040838c2a0262033c077002e000c016804300765d040538509043a560c85a82410d5a025c6c6827d0cd21924ada8de72a8a090c4db806709961d5c4844077802e010c01d8db1005a000c37980a72c5e01da01dc043005a000c04195d50076090405b80a71cc102de001803b0a12005c10e80b7280e1aa43b386930df902de02180030106575401d8241005a029c85a403b8006020c0168017016e00ec37984412c5e0a740af82f3005502de0018083008600b43798c931a25020e0168227010602dcb198a86816f5efc041c227005a020cb148a868107005c001822704c2010c016821d0e8e0454379829d25ea448c6599061033a39b435392850a0612bc36782b905ce0d6c4068c83216a020c05b95e509121a02041c08323c502a611395d50481029632a82f30d9d02862af865a80b3045466e40438086016437e409188360d1203bc0d92b0501a6a08822c8087000c37985090086192400b802d00d201dc5438123014e115c49b834480ef01dc21480ce80d3000c37985090086005c180802d043a5edca4495c72b860144053958300d225c4048802a80d3010c00b94892b8e002403495c9094901a6b2b80028087005c148802d088210a434b803b814e2a1a016c03b0dfa518c01d9123005a005c10e80030cd219246f38e410076010c00194632baa0904554802d28c6005c6f387390d2a000c33495bb2b6a019c0348051002a00ec02195d5048225c408f873f1886110471f81c501220eac2fc875701f64acc01296b906f2582c16180a11996121c05240918572) (ReplayFast.packedGroup 6 0x26e02680530ed64cb480d805d015206746838d2519c210349408d5701e6070c0bf81eb0fb21f34b6b892901350676026805300ba0ff46c996330e5a1b440ce8be503861dac996901b25022c6457b8ae9160a03cc206817f03d61f6427d87cd0d062c3449493310d364dc4126419d9962090a061cdbd191902a602693e100ba2fec60f80530ed6406c60483bb265a2fb49408c1b05721c5c0548ab12bfa5f1c39280e31432046472180f11e0502a602682b92c661b6c6c985650ed64cb402e85f5032a02a401285e527a227249b8894b1b7a26b2054c1950a5608e2053c0c7027d026e58f97c714f5014e04d804d00ba29a4be393e10ed6406c34d93d1004a029c0b88725041e4a04305855f0f121b440548053153502a636c8bb1174e079c5dc40a797222e2c5c38a9517122fdc38a872f11ae4a045c6409b8c2e026c0269281014e51bc736963314122ee45c186d10a1e03c4115409b8e8e013494080a70572017494a946f27c2107c08c809b13e627f44fc8f2314061afc206900b1446403204dc04d250251bc20f9295088e029c062804d27c2046402e82b901c6083404d8a031df23bec1a5952081372d1459d809b01e23bea053c05d009a029c7368bb0814f0134940805d17161dac9f0901b265a2d0c5cb8b7b175604641dd840d083e3ff2029caa3153e2a742978a98809b01349c68052809b02a4053804d00a6165c02e83fd041a083c0ce80c3144227c453181c30b123f344b283c314de293451a40c3841a083c0e28219018617840e181db0fa221443e78ef10a32085c1214219818608342cb8abb180a01bc9ac83b90786303c5268bd8838b30845908a7d1a12070c2f1817900de16240b08960833b083c10680a9014e013402983fd033a17842cb85a91366306458b89b114ee34040e1882d2386319a0cec0a700ba06746a040a780a64e3405480a7041a083c13181c5038608644f18a3d0485086605483fd038a098c10c825504850716131820f041a02a410c80a7033a0134029859700ba284c4ed8161038a090a133c0c703aa4f544af41c593b6284c2958455038a05c432e8a4d20de0f0c5064263887a083c10680a904321784053819d009a014c2cb83fd142e279c52b88d511a6070cac081610b9e1044209896d04821f3c5328a4b01d23bc429a84eb0fa64f6438e802484ab070c2544219814e02a40ce804d00a601745348a711432070c52c82190fde28f40124219838629a42cb820d13d216247e689650786299c5268a2a842f115410b40a780a64e3405380a90432014c1fe820d04c6070c4a1825504864d443e78ef10186165ca1b8adf0e2614d45794263841a029c0548219009a095412183fd0bda059c5564255814e02a410c83fd17a6090a053c053271a0864054819d009a014c2cb83fd041a10f412a8aaf03863f3c4a19351161e2c0c3e585350e7213ac526928b268a24f439485b50e12168c053948084ab014c2cb8219015206741fe82550386250c9a887cf1de2090c4bb80eb0e2601b429a93df18b1095605483fd0432030c0ce804d17f205840ea87cf1de24f64121421980a608649c642518f9a24a2122c7fd1251086610c8243041a02a4026805d0af60914558928f15ed0916026805d07fa01bc0b180eb0812390c5fd81d524d64f6210cc19d00a6017410c82e316190866054819d00ba013460880530b2e0ff412181f325da3f0468e40a98152014c534821905c6276210cc0530152013453489f302f2165c4fd824328da2b541e189fd149a27d2054c053271a4d1410680a9152a017454d819d1532146401284550e362b7c43488512fbe102454840a9841a0674029805d048a08640bc9345023e165c012865d015201bc28c845527b6242c48791c304a102a608f8597122a244c5c493db238602a210cc245041a047c0ce804d00a6165c02e890312022d040378519268a08648e18b4704a3027477641e7a68a00940b8816503cd09160ce804d00ba2e845a1806f02f22e2c9ed8243a68a0092120c1c3102108ae42c88bd2979086695296930dfd085e56f8775099908561de967c83e7104480941a3877a01cc4499483034506762d48052815306540368cd880a7067410b805327a20094107869b01520174be3872502e207cc58a8aff08aa059c38d821483e7085c02993d1041e182c2b0819d004a0174595869b01520ff40b181f308aa2f8c434886d10a21f5430b80c70d7e13441b141f3a7a200941078cff0e360ddc98a8c16833b0174054821700a64f44012820f07fa5f1c58f860b0ac2341c38d8377262a307a029c053048214ac0ce80a900a62a2c10b805d272e07cca7089ee83e729ec53a84550eca14ac2f083fd032a058c2988ef111661c94644822b02e21df484286bd28024a94234905d206242240138218833b02a410b8053041a081c0ce89ee83cf142c22a852b2fb2420436892a52d261bd2054c0a92f8e1e4402e821701524f44012820f0d360ff438a81e703e6115439284b102e208520f9d3d1004a1c54107869b162e0ddc3058c9b1831079e9e880250e2a14841078d41164230f41bb929910c630842dc81f32526356469385ef03cd02a602980a904834d14126416f8d7e4b4a054c0530f2214ac0b794e10a5627c439280a914c505be3c8821700a608340b789f0847305c439286d8844f49ac1b1421780a6)))) (q (q (ReplayFast.packedGroup 6 0x30e20c8a4d27be2114b2986512939014e003842101864a54a378e6d00a6082422187ed081a289a029ce6d28de4a540038421004a58a41fe805310f1030e3c980070842070c01285d70bfa0de4061808b041208bc39f859f013e5e2c20383fd081225b41eb87d906661f3484f81db017a3f42061c379000e10842fe838119f60fac0bc8379038617f4061838d06ed0e060bc81c308323bbc680844107fa032c1bb8073070110863c98797180a39b460144079cda12e467d933b19ad0fe6537933b14a50fd600387ea87db1e4c51043eb87fa0fa63bb84f687cf1e5cbc343d38f3609921e0c0070f261e6c60243b1acca021c0da43ab87fe03ea1cbc797143d0ab61c4900e845f167c10481bd2c02061cb0697c30e72208c00d800d0046055c210818b055a096a073c76301ce08ba1aec16707cd0c460b38e6e8617195c53f42f58b3a17a422e854105ea1394b4192a916b50a8e1a685f2800f4bbc00342658f26298a0bac7970f2634e209ec009002a05d2003c1fd000e1dac049c42b265a0a8a019c06324b656d41884007812616142fe87930f2e001c0b084030006102407d803304ca03041f383ab0f9e1f143a9813d211e268469c8c6104cf16448e14265806607f40498793000e17f42018003081203ec0b081cd0b0a17ec54388df11c229bc3a98ad50f8600943e681d5072a3262019c1fd01261e4c00385fd0806000c20480fb02c21e5c20e81cd0bae59e40198a8713ae03041f383ab0f9a22049bd97990a2a09946b24033885e063c20e80930bf6286c1ae80330a46164418586668067100c0b085d7004a0eac9ec871b0f3621b477885ad103222cc3be82df072d001e3c9841d039a024c0fe85fb0bae0de453189931322099c67d803327be0a64223844107fa102407d80c106660ec498c88810f9a213c0ed80070b560e544af8d08876314542198d0e86674f7c34b90db0cb24b2c84d800923a900ce0be8a6306f217f43a4806d077a49a44ca8cc70a2a34246808d0f0b361a5493284750065099e0fe879314c60de420e80930bf6175c0c78c3b085e3bbc6808897110222241f687cd0f7e10241338667000d099e21780e9084e3bbc21c8d010ef6315c55e834f193908be117863084cb56b46b64093876251bc04941118f023d42049d7a7078216441d8833303fa17f4852808b083a07342fd8793080623f4001840901f60f4c1ca8b2101262ca408893b90d8e0cdc4b683148127164442c84ad109a214c427885104ce21543ea8881116a056c149855927fe16b458b854b01521a5427a871304ca03a4994809306290f4e28a843316510c2e20e85fb031e1ce477791fb06150f060fe85fd214a022c20e802502ce0f4c1e083e787fe34ea1e9c7cf1de21c6c65343b1883a07f41d8876b0547406ca54878d0e761b9c486836b0546356c4bf43c18ef603ea1d8c1fd0bfa4294bd3808b039a1e4c2018af111fa23fc001840901f603041a583ab076216dc1e083d301c63e021e9c1cd0bf60e521e0c8ff11fa147428a851b162e2ca4b7b8b2087635e9c2fe808b03fa42943c984030006102407d80c107561644578834b039a17ec5ad8f810a2a146c59483a316410eae2018025211a1c6c80343a38a462d921cac591066e25b445843918bfa022a1c7c3ff00050e361de83818e260dee9ef874886f31e5ca6d43658e62103cbe5436388062c021adc84b07ed0d5e34a82650ec61bfa1aac549059e14b47a44007804a001c0b18353818210140ea40f78406109ca5580f7296d05760ae800281470484051433d8d1642ea17ac45105e90b9e16c82e6802f04a400b4085ab9e02120d0c5e5034109fe1c0827e86770a1c67340e78ede039a19cc04d089101d6197807484cb1ccc13243378e6635ca19ac4df19c90cce317864c86630134569417582ea05b218ac7730fa50c0e00e89ca825f04bc6f642f78eaa11c217ac91b0f3906c601f81b082ab1dbc0aa42f387123bfa173cdb7160d0b0e39b9346855b1cdc50242ab9ca63dc2154d0c521950a9e13091b885434dd47e94299925a509a149c5e329fd0a4611e88e8851b101400142898da64d2a13ec04d178502c612280b084f71f6445780a884df0ef41a791d284c70ef476991d304f244ea11cc4dd09ad08ae0268a86843319bc37e42178df61bf43428bac83cf144465d96c926f507763688504838b41648f7852d23e506ce2918591099503de2dc856101ed00ce0199290833f1b84ba0419d887a427207fd2f9033d030e99092f7188102a635f85df0ef9029e0be872f0aad028637484291282026e374932d0852231407f85b70141024e2c7846080bb15ec94740539962024a026c617009a39b4026805307fa026c02e80a717ca107c3b5932d20364d14012872502e2024c5778aff1612103483f409381260ddc80994b5081a0ee466a40a797ca070c0639281268a00940ee8cb115f2283c7e78af50d36278a02ec04d00a6026cb1986d127c24a040538c03184e0174afe820d004a4e5c0b397d9182d017602693e100a6029c3b5901b181a300c6c9872d2502017455c8161077202a401293d126e2287c4c381b2815314ac38d8b1a814f014c04d804d00ba0ff46c9841f2c66157c2b280a717ca1b6c063876b265a4f8415c928101fa17d44728aad1bf6461c01285e527a227249b8894b2d76030a053c0a70485) (q (ReplayFast.packedGroup 6 0x2b344ee8ac503e2100c56041a188be114c02681f5048504ee08d804d0882102cbc08207041a03ac4fa8b55151e2cdc0be84c116c2465c3b292dd0b52165c5ac809d19b22d5c4b686af0a322d543988b5104b2515407687dd0fc21eec463813b0f060c3c753411b81d6046c20484c10006100c3a4411b89825692089c1ff000e2b22075cbcb2f02044c103820d009a068435784410982102c9a2802508ae0a8c2cb85a912da027412c87d70cee03ac0b185dd023601b40fa823f18124024603423f877a4da43bb8ed083eb13dc3bb9012823710dc5338a65142a0fa412a40eb88ae0a8c2cb896d04b216a432e809d0bea046c11f80eb15562ad40fa834d1d7903ae0e180ea847f2b945818b2f069a01c475e40eb92da096404e87d70cee4df43ed884901d62b9c5748abf087503ae4b68259013a0d3411f80eb1d3a0edc0388af4823714844f289e113b627c44f489e7047e15ec22a811b1d4a120c8c242a3809a0a8c19483f9080e128c606440782c6178c0be83bd26d24c6c3bb842b23a10fe6036816302f252cc9c08cbf1a490ca625f83f908b50a8e17c83ab0886070c9be8ad70fb61f74076881d0f76495c1df8329166a1b443698b271d02506c58f82a31629044ebc0811304220d5e204947082272f2c08941a38eb61f5c04382688227102406f80030d5e1304bc081ff0342100c0d1859f12da09641ab8c0103421304204800301be068c357859f12da09641ab84030ef25e040ff8a5f080e33dc4c58cd3094e08fc1a680ed0da637e48b38fe31bee342c339961f0226267c23e8d5286af167c4b684030ef21abc0458793066e127466b8cfb13260d3411f876322cd068e0d084090006100c260837906ad068626681a1009a51f20d0d781099a081c10684c7098a16a402684410346165c4b692dd08360682238c59712da265c19b87628343027412c84b103422cfc2388b77152e2e5c5ca817901da51540368519251906863eb8677009a134403683bd1d3e3b443a0823f0eee06845bc8b7b09260092268ca9315320d3411f80711d39068e4ec8a0b13fa27fca5685890346106c4fc44cd8812110420c84412f022914a3184c5098e167c4b685a704b247741a68fb50902457c1db85548903120411f91d6899710f492444c79cda1316bc084c1178601341068207088232ac5e1804d28c610648fc84b10f222e745c19491169512c62588b9e89831024b14443782fa0ef4a59843718f2286225fc3c7077a29b2212c425000510ae2158bf289632a945c28b4d09020ef420694570fb61f1440e93332bdd12b650e958114bd12a6254840f08222fc2254d66d1861129e207880728650ec62cf83b10eb61d7449793fc89471e44607449f8806301224ec40314c5126e2088428892b1e4c67d42ff83420bfa242d3650a9e2a1217ccb0b0f222c2206fc01d001e086c10f84d301be1b3417c4481970a08fc5cf4473a9da345a238c9fd069a2dda236c8ef2c4911ae58084611549119e0bc8c97263633cc2068d3888c300940b8942a87f3058c2bf8c9703864cf43e0928b07f250cc214445f97ae1e445ec445b985a288222bd3790d9a179c3dc86fb219a1ac4596445395961e44566444395761e4455c44338f223352218cb4f2791044e4cf811288570d3450f44299492104c50a442786ae000a1f5c3eb1a690fbe203800286af0fbc20340439c0a3894a5680430f262d32021ce251e5e15543c9946d173e2e144928025084e169c4bd8bb300862ea48368356884f1614a2b924f2bdd0fbe3c883ee884b100c57e4407880634621fad5b91b290fbe2018d1687db31f40458b5e87d71e4469b40938ed645a404943ab93e21e444f743618812022c2fe962906c21e4c001840306f25f6c4c9826686c31024b1485fd06c20d8e1e9837886c31024b14808b000e17f42c8877b0892102c4b6821112f61e4c00183ab06c6100c0bc97db13260d821e9c403000506ce39c81b307690f0627195d509c90eae3c985fd1a122c840d583978b0a1da21b0c35706c234021c6d09306e242521c0c51d09f90c4600a85b283af0eac001408b804a022c0b380530af2175c2fe871b080614cc001886d08121f541ae80fa8117001c21081c300a600943c9879703ae5f6c1bc89930116106ca31877b07fa3274060952d0a3a200c68041d79cda58cc36886e727ae3432045c08b0622001c2108053004a15e4bed83791326335c67d859f09fa172c28e85151a123404687886503ae49e2188d2952f7a0de20ebc45f0f3d03ae1a685828117014c01285790bae0c4407585fd011639b443c40eba5da075c98c877702c603ac094824083af220c3e288810f9a21fc94581c302c605e49d293fb03ad0c46003842080a70c4402980250702070c3cd805306221fa21c0c007072d0c4618881c31cda014c1e98024862339b4029800707d9014e012805307020c4400383e72e9a00940298167000e0c449438ca710da0fbc1f392950e4a05c41fa96810dde41da188c02500a60c441c0c1c30f350c46736802500a6059c00385fd0f261c6c2018ca7000621b4204881907de03ec1888c0f2d022aec2cf809f12da0ccc5ec83b72c6d0c462fe80531cda001c3c984030006102407d802502ce1c6c6538ef1116621b43ea85d7045e3bbc0b883c1183216b40ea83110efa02f461086bb05be030c37f8c5b1195) (ReplayFast.packedGroup 6 0x51c4b4827505560b5416c90e0810b5464133407198524242035cf251e560b3c7904057a52a01c43c985fd08323bcc02b855517862d3422382091c4a05e4035802528da0f0c06195a480d717f402180fb252a01c45e18eef0f2617542c88a4d16c223dc11283c30876446c1a48b8480af4a540388ef308321e5c3c9804301f617542fe808b080a02146198d1b0386153459a858502c205e42e78fcd048225843e683c301d201ac440806526f605240a180570b1e1a640fa829c8287275c4ea85170a223cc44e38d6c810b17f4021815d01163bcc20c879301f6175439c8eef088e1644bc59679066e24ac526896d0ec223dc33b80851602264c680874900e618c40f38d0f0bee12d49dd96350ae206ca042c59112da1ce449583372cf210143c985d50bfa02146a58bd912ae05843188241283203a43e583152516310cad8898f036631d42b8888e810b16444b6873912560cdcb3c8225010a38fc0d9819104b60eb41ee813915e20e5c5fa41398692447c883831721ed021620290bd05ba085c31883150566050408389ad07862c5c55d8b211652070c0b740718f2617542fe8071010a15545e18e2514161ce477790d101d62ea444b851d11065cf442480250b2229343b08b610cee154cba3408580e217f40038211092101c620c8793008603ec2ea85fd030e02142aa8bc314161ce477792e528220ed45d4867716c208f444b8071044a0d3c1458882810b1e4c9778419030e13e4b3c8797008603ec2ea85fd011605740428a8b186603040e189290fa21f3442888810ab2015c10a8d6510b2146c4af8d6d027212acb0189ea810b164c2918419030e13e4b3c8195008603ec1cd873912323bbc972941112da13ac1da8247010a050c3fd81b324b6560c621831d069636d20a1c63100860c0436f89df01c6326465b89ad082a20c441a8825106e0f441e682251b3a3d442e884ef0dad047608e84192c424bcca28930f09e60da4348868902860c521abc5230bd2035cb4f4215a5a20852185d55d082e0b2a157c45d0941099e44d97fa842b0abca7b854083eb4cd40e485b70b7207d42a387991292490c0ab92f32d4107d69c2964326164bcc5ed83fa83934cd47f9405faafe54dc02f413bac8653dc64640b78b120852021c3571796115c13381c9180233dc2608d190822262c5c789890086102409d833d016e211457e876303ea0c2a05bcef7016d0d865e28c31195235d2133c3610392010c22b840902761a5c19e8845179622fc001840312422e6c3b18ad504cd0d8622d81c908ae2a840e4845708121092133c3370049072620494712c52116c02183630d2e0cf445f88450f2607240458361066e24e43b141c99796010c2048697117e58a422d8927084e099c01240438d5e2f2c22d8043016e115c1e98b8f15fa334c6298cf7098234643b28893081e207c40e87df118252841b28c010392342a1e9c45b0086115c1e98ac916ba312462e96d706ae2f521e9c4c10812116c021813b08ae0f4c22b8aa11242247c5cd845f0006120456a8779004a164419b896d0ec609648b9443b969a2ea40bc80730f8e145cb6a40438d5e010c003845b06c21084021840908ae0f4a021c0b703fa2f2c22b84c12b4a010c3c9843a8087115c09d845b09821024021445f87860edc54b413b8d5e2f2c22d84c106c604ec22b80b703fa5eac2398aa92f525b5c1f5445baf0a02da1b1c13b081258a422b8362827704ec22bc0b708a7083c19c443b97260edc5cf40eb8e261c6c0754439843659fc4d344378bd2118a215c1c327d652821fac3f504d103e608380f88853070cb5a4427973e2a9456a8b92881b0f141e18c5e84ff417c13f838306da4092203ce8518f603c45a243f9941a27d427b89dc87df47443a891e287d3249c04589d285472e4c0038d1884ab0a8c12a43819402001c53c434d9416022c544430b866e344206fd46b1a2e1c6c6b740b7979602da069c68b2e6102de06980b70d5e037c19c820d0b2e0cf4185869725ba2e8cabb8329237a261c4828cc28653204c3b0430b81a616a405b42ff9d7e1bf205bc0d3009a110420586af0616081c17f9629268a009439280b706520d343c88aff03ea300a1a6c0251a3611ac602965908cd02de392802508c202dc655879115aa2e72194c0b70f222e42185c33901a502de05b8bc685ff2f9406941f18aa210e410840d397960bfc0f88e6d0812034c06f83ef00061d942018cf71312262c34b83570892300410884cf28221b4433986f685ff034c00381f11cda102406f84490d5e084418587930006100c24e849f1a02335c67d858107010a8e24d8a11081e10a212aca6f14421034529423f8bc6059c38d8cb883e313040698409084e1024260836301a506860e1848481cf33dc600840d19a5034e1ab84c101be04ec19e8697117e10243bd8bcb0d5e112420590db04225044185873303422e6c5a48921140e2f145c08ba501ce515c5db80d30fb906863c98a0b124e2d345d480e712de2eea09dc4c11785046e026948881bf2f2c06f40eb8fce009206fc0eb2f02046c026820d040e1104205813b098206846308ac3179a1e440fa8c5f01be00920d0d78101d6046c10682070276130402684410816068496e85a903e205f406f802502c607d45068bd1179e2f8c73d8a4281bf16a496e804d01be11c417f41f1954e))) (q (ReplayFast.packedGroup 6 0xf541eb818d04d643e487d837306e20a0c882901f1d1225d40d8426b84d20984148826b1c3e26b488586f32c0a450c44890c11fb906361348dd3223643dc6c08f9d04e225d40d88e8c80634bbcbe38261008603ec2aa803119a60d240c6403180224bbc0078209008603ec04584210f2603440e18d0f1a12340401892d2831b300468c8d0b19ee06343b280f30da6230c1b241598022224413096050412003c02180fb25d605642b88c37096e0e342288031087e1bcc7e5445199a6332c2888cce80e3082413097c7008603ec20f83b3155208941a48070889f189430c839380861b3a1c3d24b085e41c20f3c1e707260e1c8574393a1be0e4c84a438d889e15f41c6444fa02e40641b7900e83cf079c80e43f584c20fd2226c27705063a2221dc43b1bba37c221dc36f071238da21ccc85186a5ca220ac4151b390f4e2cf875e81bb418c06e840881bf013406f4375935a02ec06a838b071248fc1e98375204510c6b6082fa884f098413496bf04b110962128fa706fa3e2a212c36f07123e5a20bc5650ad64aea20ac2bf1bb50e5e8b88f9d135a0dbc1b8839681bb0e2c1bf80dc8813426443a44039d820d021f4cea90eb90f4e91f836b207a412c00683892c7a40821e8c55b21850f361c4837d23350ece1bc8472873736846eb82d11c0d0e6605d82f307163c3a1cbd02106eb0afc78342e786ea0e5c1b882e720710e5e83e8f6286eb404416082cd06e23dda1b1d04f05b23c42192c011001e107c924938508610c766bb832506e20c7218dc31b06c647f41bf922486c70c6c1c5837124210c968e68f95057e468a190c3711f290c7680890468637422c833837320e50c5e16891ea85db44648e682d11f290b765c380c719e90b2e1408db285570e7488f82d91c21027e008800f008603ec1028e2322320dc48c788cb02e20cdc38f8bee803f124404f801e81c7010c07d82a1191a387caf580e3070e442462883d52f164c02150c3dd04390a0629e85ea84ff31448ac838b1c3d095ea60960e8467375c6f782c11bb508866f18ddf06e236ea10ec21d05d2088411982df183a3de2119d1cd06de4762110c2d11c69087642b8f9c840b37646578d9a827b360464590a718563e9c1be8f42820b44c48aa837322790376a9891c481b3010c07d89a7260203568b6917081770a84a3c9126804309fc140401d843e086c2698458801f003c082804d13125f6c3cb8e6d1319003e05d80d50086086c010800f003a0874110829701b203746fa816d0d2e10e206cc21b043a0a5c02180fb0c5a087c007861d044245c406c836f073e0dcc34b8723220902ee06a804301f602ec09e80bb020a01344a687930f2e2554924895081770354082804301f60814082804d083e02ea102c629043e086c10e861d044a0edc6e98e1f135a37840f786ce81ab041406a804d040a26643c9841f1341081620c80d5820a013410d821d2cf2266410280d506e9081602180fb043e086c10e8945044a04e44b989410dd21e4c4d0413d843608741108225076e44ec46d90fa820b041409e8201808603ec2008002827b010c07d8629043e086c007801d0c3a510416582ab0d9d041602180fb0c52087c10d861d020a0b2c36793bd02ba242a082c04301f6087c10d800f003a0374a2040fd8a7e139205fc011043e524a03fd5190466011c17e4077843a095c00fc209008645d4046801f0032211c12f86150f91008e379909c803f0044009813c80330a6cb968294802318ac317861b003200441768ca2803302fc315862f0c3600444e8879305da275a008d345020a0814008804d0c5602fc30d87210c4e007c00c804301f6083c36784051371007e0088105040a008c07e82dd0dd625f405f895304024af400c80250e2a23744d788fb008603ec1a583a6802301dc08280fd0022007c940804300fe0c5c155d3bd01b901fe05f9357137501de082804d0c5602fc30d872101fa1144313844f097a010c07d86cf21ce1afc8e09239057a47ca011c0bf00ee26ea00cc0bf0022008c00f801912461c5403f410585560412176c6e12c650aae05f80fd08a2113c3cb879328be275a082c0bf13a225ac65140bf817e29a422780fd017e5b2c4be896b020a047c1558195063a010c07d90e905da2704012831b126a2484209840520250c76155819512d6010c87483e913820bb2155c0fd017e25ac15588ff00861cfc874978b07d20f6c1ec83a305d90aae22780fd017e5b2c4be896b020a17dc228879311f224d4aed841313360aac490817f0eca070c42f431b80a6443a176c0430c4e186caa386cf06350ab612f84c8817f03f415689530c4e010c00f82b70022037420e831b0c4e010c00f82b705da0044311861b259602fc34b833328924fb205fc97d05da00443118019012a096c74d80190c46096c00882ed012a0b7405f86f3299a233a18dc04301f6004430d92cb19190bb617692ef0972254a176c1ff05da254a18bc44d08a25f42176c0fd055b1bac16e42ab93361cc44e9428b85da4db20bec57b02fa058c037896084eb09d487a83211fad09d6192831b1fb1099e3a18215876a0f541d941f59b56574a0f3c2ad2031066e03983c3044a066c0d9c815073106462eb80070bfa0f9c1bc97a700ca16140b083c31309051e1be9094828760141199519046a011c0a140c3949a164406141439b22) (q (ReplayFast.packedGroup 6 0x3ec15582a102a20b7c16983651c223ddc1ce8f7882a3010c07d82ab05da054416e82a51f460b448ec42a5873a0a9216ec3171f6d0a96026804301f60a9467b8cf5170e1e8c06388211f0a1e5c13b83ca8557238c88c837105563d3c8a9839d05b90aae15583658d7e33d21b0c3d700ae4a5408e80e2861b1d246a581612b490a6638e871f045d0a065e1816104af5e9cbd4421d808658cca3786db056d06c6482954c813f010c07d801f061a0f74026809f023a06c42aa8e252b4a08741e188e32602409a0d8c3fd009a010c07d801f061a0f5c04f811d01c606c4007808b040b164419b896d0dfe1bec34686b3011906c600f817583222f0a08ec11d07ba0f5c026801f008603ec223835717860ecc0d8821d00ae5e9c47183b902e90476021811c83630f5c02180e30062047634b80c321a900c6026801f076600c4bd4409f803e010c07d963328de1b6c0d882b70f32095c4654031808603ec00f8161061a0f7410e83e507c60f5c02680e3088e0d5c7118031040a238c4658281053205541e283b9013e05c46de811d1a690d5e0218145015e0a545b386fa861b32349808c5081c70c34229801f008603ec6358b5d1592314c06386bf01c605847a79301205d0c361fe8453003e010c07d830d088e080c1ab8b1d15fa031c35f82251e9e4504892814505063a621abc04301f6007c229830d06ae0ecc6828d191802219c0e18cfd260a05bc3e58d0b2516528437d84130dd6334a1abc22507863bac98088e2861b2ebc5508b8f0d7e0f0c11291408337057422981fd169105760fe8453003e010c07d8c31185e2adc499876502ba178c2028c0102c2066c1eb83d90832106c6058bf107720c3417b895b1c4d0c3602180fb004a05c49ec871b1c323bc456d419b88a6300418696d30336309218ac95d0a8a1c7485e82168337007c2298ab702c2010c07d8405126630c41818c150b12066c4e68c0a833724cc1818c15003e2adc02180fb0e72030c075819b17a90c3600f8453156e30040b08933008603ec5f88303182a162418680c317aa08941e1834900e6446c827870f1d6d0c364998c0b09520ee44b28ad51c7a070417b802480e31e44038401180220d5a181c011100503de00880f685ef00441ca42178022085a050c0110141026e008809a806f004401b405980220162165c0112a190a7e0088cea831700440c541fb802207ea13ac0110c6508fe00888a084770044591422f80220c52113c0110605082600889a883bb00444ef41d7802214320dec011116106e600891c2836f00445d6418d80224c220a6c0111bf5052e00882f681f3004421140e580225c0a068c0112ded02e600895ac816b004411d40ab80222d3a048c01124f5023e008927c811b00443184081802217a429196c480e31d1c3cb8453003e2ccc68c81fd06c1008e22987910171007e011808d2f06082400f4023ae9a0824303801100465f1c03880810eca17c400780250bb614843c883ed045e200c97795a5011631946298c5d17aa15ec11f8731038605fc431928b117621dc5e484290f0612ac63980e903b902065b0808b18fd01c6007801100e20824068820900e2053c040814b1236010c07d808f1356004405a88ab017d01c603880250412010c99c97c700464bbcba6873f2b4a0ff402180fb01161d240d58c6517aa059c11f81c3044d02261eb83d5053d01c60448071011f08240218c2880e3082402180fb215623ac038808e8113082402193390b265f1c0118091011206d40dc92d5287206042a3974d0ca257340218c2306d60e343a440918086308c2a6923f0022164c00780432da205ac6118083041206f4be3802301f60974ba6823b2f16106c04880ab0a7a03949d5874900ca310c6c0875b0de6050c15d80f9079a46aa0a1c27522060c347f040f987120dbc15d91a481cb010c07d83750e9102ae291804301f65aec3678dc925c102461eb873e811f010c07d90ab01ca23aa042ce511e7609c47a1407f857a3a2a018cc8d07ba360464588e280471534ba680312f8e008c03bc0430766075c5e1406382ea0faa011c043010a008c03180ab275601c6237808880c701fc018808500e2010c07d814304c2008c03197c7067e01da031c04322b6362412e95c701061be2011c2610412008c0a6808f11de018cae386fc811f0824011814d010a035c018807f00e2050c00797c704c2010c07d811f178601dc1a080f908da06dc392805301be456203bc3b31552089409c4071883601c2011c08500fe050c018826104120204047960500ee09a4011834300e25e2a011c043004603ea03bc0771b120242042c07f0286063203fc14304c2082402180fb010a01fa0a1c2610412010c07d82cb02860b2c10484450086106c0d8804301f655740d280b502950b2e104826b87ae111a03ac0752b8e1bda0d8c0af29c5063602180fb041226aa018c20904c20ec42cf81bd12da0974473873f2f160f5c1ed820904c20ec42cf81bd12da09746e997c7008603ec01885710ade158c975875d02b20b2c0f7819c82b3010c7e840318e7e5e2c1eb826104120ec40218fd100225e2c0c6873f083e0f641eb83d50836082413083b10b3e06f44b6825d04d21a543468dd308160ff400797c702b200c43cf81b0831b082413083b10b3e06f44b6825d04d21a5439f811f008603ec11282691ba6) (ReplayFast.packedGroup 6 0x13407f804307fa39b4151876500a61f3c3e887d50f8a3bc43dd88b901623414054871306f60044210841d008603fc0268c8f0eb6297c34a834f0be633f2058c0110842107402680ff008607f452f80c10162314c1a7806d026a03a421793b919ee05dc2b980b72fc502c60088421039a17ec07f800f009a4f7c17b871312ee3442029c04d01fe010c1fe82932d4e297c0cd8d048023013407f8043001e0ff40f080e71cda2e3c68c81c30eca00443a48697067a4f7c38980b115fa2294688891d0e3a1c7c02984c503ba528413d8d048163070c02680ff0086007c9728a5f016233da008c04d01fe2e3c0e18e6d1a32010c007801115fa007c2cf8a5f12da0a4c1a787cb0fa24a2c3dd94332f8a33dc66997bd1dde0d7c275871d19fa07742f98d048023013407f8b8f038639b4021800f07fa05e40658d0b02de1f643e6892911465a9c52f8d11002234120b7c04d01fe2e3c0e18e6d1a320784a1881e30816104c02980e919a61ce437583450a0e15c412340cb82f2070c02680ff0086178c68c81e1001e0ff40ec928b28620c4c0298cd31dde33f42c4807302de032c4b08d051a22056c18a41d9809a03fc02187650386178c00783fd0f9622b445181db03b25a9c688815b1a0a151438e83150e26085c669877d0da2104c1a480f3059a0c9a073c04d01fe0ecc68b81e1009a03fc02192952c66364ca378b8f19ee1b44373872d01ce334c0e1817f1a1603cc0f587d90fb613ec3e6881d19fa24a41df8a5f2d0a314a07fc2651cda1c641328e6d098e1084b1986d10dce03fc3f493d70f2e343207fc2651b2615bc2af96330dce1b44007841f029a51bc0458523098e10840e185d7072239b402b804307fa007c24a849908be1bcc1f586532d12151c17f83f50462056c07f8c548933157c24a883b0061125636486450dfd0e461328e6d00ae1fb2132c057092a010c3c984c7084212640e18265003e0e442c283fd0992342498289bf0f961f34687928b11025bac7be44c98932022c02683b30b221e4c2eb8265003e0e442c284c70842003c1fe80110372343c62b8727077a3404a878984893301342aa4265809a15542648265098e10840e185d702fe010c1fe80c103b61f2c3e6928b11025baca1981e3288a156466b80e91a1e126468044c980ae1252263c04d000e15540038e6d0e31131619e8332833f1cd4007892b0e3a067a210c04d08423002090ce152e4a04847c0415582aa11ba260c6b3055512fe038819a896f40ac8f982cd1f1112d632786f889631a24b3a44ab81064a0a15cd1111e960afc8904101af2e0d92008c5e92ac612bc08086e30bee024404080112d5d02b615c80ac85430ae415041c9857207221bac2b906e912a615c8c2288070ae4201401985720062185c2b911ed03ee15c830a8087010c07d40838572020a11cc2b904710cce15c833286b70ae41ad44a7857220ca015c2b90055128e15c87c889430ae4520449f85724b3a24ec2b916b5126e15c89c8834b0ae40d24493857242ca248c2b9216d121615c915a89070ae48734481857254ba239c2b92e5911c615c8eda88df0ae46de446d85723dfa235c2b915f508d615c823488cf0ae465a4461857214da22fc2b91445117615c860e88b70ae4414445985724b3222bc2b92f5d114615c86b6888b0ae4985443f85725b62214c2b92c79108e15c966287db0ae4ae743eb857254521e6c2b92af90ec615c9572872b0ae45b34379857254621b2c2b929c50d8615c931686af0ae4980433f857211ba18bc2b910710bee15c870285c30ae496142df85721ad216ec2b925950b5e15c87b2846f0ae411b42b785721b3a155c2b9056d079657681e51f9e03bc3db82d7265d02b696781d31e8e17a4056415d80e20572152c04301f601b41a78eb710663de2150d2cb06d601042464193808603ec2a3819284f309e47bb82bd1ec509e616a82c9231109de13b81c5838a0b5415e8e5484ef09e416a82c904ed09e685f82bd1eca06647854277a316066481c42059f060b248ca41c59cae0b247554193804a047608e819305aa0b5c7dc8fbf0a5a3c6a0c9c1c505c226d20a8c45300c90476b05832305b241e4916852d2471038e17d834f04a9014e6008d19082233da018c053008603ec0ce804301f6014c70f804d191a42cc018811d22b6027c00f8ee90766323c2238141028a1bfcb9380e3061a015c1c88421077a571c19f9714823b010c07d929522d239b420f946f1b263ba407395711c3e44241ce87ec8063010c07d8053191a42cc04f80311b2655c48b291088063027c0ad804301f602240184075804a05940b38e248063010c07d8053191a42cc04f8e1f06e20e2c884915920e2015c0718057009a030c0188bc280a7027c0ad800f009a0ff400f804307ae0f741b081512166456c057821d023a038c03a8053134e088464786ff032605d486686fb29c6052c34688670eae1bacb7c942e80a70f5c04f836102a202bc10e811d01c60134007811f0aaa0de4102805280eb0f5c00f809f06c20544057821d023a038c02190a322b60f7402680fb054201d41c8827723b23b6413c830c84ef02bc0ad804d003e3a1c0cc83571d86087413b830c80eb007c02180fb05a60d944468075214e066475a4075808603ec1528ed7074a457c863835700e90a961ce81991d7505461ee83d70086))))) (q (q (q (ReplayFast.packedGroup 6 0x16d432c8361248202dc0148055088a0104005847108b60044033831c813748347669209239a483c19d8ff880cf0484af8402980aa0144238845b088a0d84b21872505ca4e1404d845f123611946c980670051026e0058011009a086c18e82ab08ae4bcc04d8069015a0eec03140ad8052246c6488eb080530044026802880d30c8478d405580aa196435d805106c2004423882e705c2116cb21891d2e850156222804108b60154af8844500161aec1ca858708b50156222800b0d76116c090844500164e1415583dd08b601441eb92f305ca1c941f2805508e200441b080ad00d2007c48d8eb11e120dc47ac40ad80220eec07b405580a21114020800b08b6004411e829b015a0f7402a8747077625d49c282ab08ae0eb407bc04d086a018a056c6bb00a211c400883610cb20b9c384813b088a02b422d4055888a116c020823d2be2015411e8051088a0f741eb83ad08b6010414d897507ca01a6008804d0f1600a6014825680ab08f4028844507ba0f5c1d6845b00820a6c4ba83e508e2013400f878b00aa1c9448d8eb100c60e7c1d08f8e80ab504422d40518cb20c94238805506c201a4222800b1aee014422d80f702430a3c1ca86f681ef025c056c0412be1025e008804d05010146028859f0b261c92034c36320e501462388055088a002c6bb83dd00820d840da845b009a196424681bb0ae610f400f832528224e145e18063150e0aac06080511cb63e2c7cd8127074a3bec1968f5a80ab015404b806900131114020800908b60484056409786c20154238845b04461c4c04b812108c21c140af8725039215842bb81fb002201341fe946f1c1a06cc07b8a871786001c06097a902c23c420d9c21100e22f0c0318d430ea605840d941fb80aa025c09084610e0e490432c8361016e111400581a503e310f41fd415f88b6111402083612482015404b812108c21c1c0058659016e057a01dce150075057e34b843d2be21bf41ca83fa8243116c02685b7087a048422f82eb0bd60fec48e82e0824316dc22280410016116c2f48be10e4a0fec34b95f1020b0e5437e4097888a0104004845b012e02b605685e90e4a1a5caf886fd088e10640af40ad88be12a404195f12e5212e448e825e812f11c402a8361088a0104230814f0e0e188432c9241016e116c026832504d60fec20d8419012e0ccc5434055a48211c42dc85c900aa118427284a8813f0134a79406988c21c1422d84a128221c9202ac3e308e235da028c3611e1a004402887091eee0dc47bc40519f0a111402083610cb2116c00897372c462474af886971ef21bdc170831705cd00ce39c83d2805f02b4bf74005934e00140288e3b02a600bc0b885912172010c01f975700aa056c21d800f066e0b0c0de809f01b20454019405580a200bc4d38005007e24143c2930d012901460028043134e42e400f81ad134e085c13580d4805f00140f889a7005e06b4849402f800a010c0f89137217201344d39093087a1e6438b802f0422051406a9119034a51bc6a183b90786018c9798064805f269c01f90b92eae1e640b8843d1e6e003c10181fb08da4f4c09485411d6100a61dc8062800b07c4021802900a2269c89b8e8f020a36047b481fd000a007c1ab4005850612f426f912f0c8600bc243844b10861eb40028fdb08d6424a028c1051d1e3604099828301aa44640a48467076243e489a830f00aa4b24acb402983e204147478d8102660a0c0219137134e10ec85c82170252035488c83e300520144897926d0a7601a2028c4c3025e0a74515402987c600a409984bd07ca13548978643090e112c0908841108613bc40787ad06b2397cb99830100a2313c7ed4217893e5fbc7a38799015e150421b8335221107f63ba913283e3010c1b78389087642e40f88f691b020b4c15d9211234a0a2c1f183e5257507c61b7838903b2473a0f5c1eb07120dbc71c41eb9be60dcc6ef4129884a04a20edce4506fa378a0ecc2d10849066e6f48e3306de38f20cbc61323310656b328087037505be6e28dd106de37320a3c48900f904d65928b1d0a162c4a094cf4106e63d4a092ce97050a3a42090c4c307e5042e09581251cad04260948120805b5c94099802c81ff0a4422683a881cf437c0a390d8819700441fe871b0bb608b205bc7092ed102c604883fa81270a1c704406d8b865c8c1fd4069a5c2194c15b405386860f5c1a340338d5a0ada008c0ff009a0044210803325de2bf2019c04d01fe2e3c02180110842014c0e08033296e297c04983b3001e01a467b806d27be1c4c0548d110b2206e2054c16312ee49ac1a9406d809a03fc5c7804314be03040ca8c53077a01b41a782a52f463ada034c033008601340088421032a024c1d984b901fe2e3c02981c1296e297c060841d0bf60ff439c842f23f6063c77781f104a6042c084847f0bf2314c04e8ca5054a34440b8834f1cea065c0674033808601340088421032a024c1d9841d01fe2e3c2fd8cd30152080c52f80c1069602c439c842f031e4dac33383b51a2205c401981630d2e4f7c7868be100d102c602680ff00221084054820314be334c021809307660a8c20e8cf7098a103c1378c52815303fc0268cd300860044210809307660a8c20e805303824a4c67b84c518a628dc678405380221084026805301260eca029c0ff009a2e3c3a380110842) (ReplayFast.packedGroup 6 0x52843fe9304814327ec068808b0f26028453140d181a2297c0248a5900be010c4fd97ef080a031c070928114c6090c20987912026298417189e281c3017c0f0801114b604640798efc81a31e4c5318e6d0fd1017e02f8a4701a2114c669405f808603d402f811f00df0124bf7405f96ea034466980ef0022039420c83af07e2335c1b4805f09365cdca4c843280bf03dc66680e117d6004407780e5083253bc0e180d119a6031408f93a100be08343018ae3199605e41d3858900de33444c383312bda394207bc0d10092334a07ac0d119a503be07080d119a62fac5ba811f009200d466681e5199d03960708beb199205fc5ba801101ca24a43e5928b2866335c6c9876b297103965ba80e117d6102c122943081c300440e68b75000e10746699015040e530c1ad81f707ed03465b98e6d144d024e0498124819f081c08940cd833a010a064c58f055d02e61dc840c8167004422040ad88be010a054c45d0085029e22b8042814709843fd409b849a27a422a89e68093026c02492dd009a4ef40518a090086090c0d48405143e51a480940a38f2201242e385e725ba028c94c8a8a8147026c02485c7009a4ef4505824303521c5427b8a20813701242e385e725ba4ef4bca83aa80f318dc746406b80d639a2024c1a926f2012408f84af0bce4d1449e8e810aba47c2024c0a30092047c2e385e725ba24f49bc85990086090c08d84050182026c221813f00f22b64067409b8092179c49e85990236010c05185c725ba026c0e1892901de1f2c945964f03c605fc17c40a38092171c2f392dd268a24f49bc80250aee1664290811b0146026c07780a7178e2e745d3873102fe10440f440a78f22084c55240a3968a2d2c5a08a8d014e2cfa04dc0490136028c96e811b0f2234aa051c5c7023634b204dc5c70bce026c5dd85e30386010cbca860304861014594817d1a8d026e96e8791177250cc3ec82510085014617e84232881012608f85c70bce4b740269345127a4de42cc80430092014408180250bb6026c0518ba7182e058c20282408147040c08f811900de028c5dc8c27018210140bc80ce8147144c8008fed080a0af45e382891705026e59a8b27162a2a8c55c8aef038605ea028c11f0086179c49e859926f204642e3804d0136014405181df0a26071a051d0010f221014552409ba6f24d142e380250e2a02a404d834b16762de42478b7c8137047c20381191fde1e443a88bbb01ea2ea2028cab315d62aaa027c669043101262f384510782013c0578049079d013e22885e709d2069492c85950b1a12ca023c035095e010c92c855d090500d60278047009a010c2289345090600942ae847d08ea182c540820d0a0a1acc260800b2a9611a4bf786ff056e195401a86511e9a43bc3a58eb1136a0d54191404f808e013402184512fde4d14241855d08fa11d43058a81254a083402885050982002caa5804f088a064a034c6bf140101463798050809f013c034407d805a0334056810b1cd100ee0168229021600ec73440478dd6011c028406b859e399a016c1090059015603e806b05aa3132023c107008e383c03486ad0dd601543248b6280fb01ac86482db212101a6026955d01f65fbc024936080cf246c39240559d020adc37d404f8d5a192415b40478dd60154083810f1c1e0acc023804f056e5e5a02ac6550969013e10f872b0bce11dc257856308f61954272829f009e075a023c21f008e038405a85e70172034495680e480a3141c6608504804f1a24125400986c21964222845b08e24904020805500525be401380a32e6e1c1c004806900a239f46be8067027501a63a3826120b212a434b84bd01ed014600480a32e6e18945f080290e8e0154028845b04c21114020924108e200441b08697053601f425e84a900d20c748419087025a0f3433c8fc880fb00a422d869700121d1c02a826124820d8403e90830192421a03ec02908b61a5c00480a32e6e1c1c01386592df21d1c130924108e20d8403e80c91b7e3c5c15f8067208501f600480a32e6e1c1c01386592df211c41b081271b82019a004c36108b6490402a802901462f84b9b801100a20dc403e80b303321d1c13084710d2e00242548069241a482409681468013116c222804100a200a434b829b248201540518be12e6e00441b8807d01661c1c31280270e8e098400584710cb212f40e482bf03660f8c1ca83cd01360024754832881671d1c13091cd239212a434b84bd0192472a03ec0a317c21114020807d1d69028e014924106c257742dc80090b2201542228041001611c422d80110d2e0a6c52682e102420c7203ec0270cb25be402a8445008211c45f097371d9a361472c8707057e3ab4033c3e300121732013c0290e8e014422d8261088a0104013800b248211c400883610cb216d405b84612bba019c2548697097a0a6c0af837100fa4e4475a8ecb1d8e396405982bf1d9e0e54756407d86e212f40cc807d239603248e4407d897a072415f812d0366119c0a4824d02ce01f4903920b1fee121c051407d819201f4245920483933e4c0648f9083674684064919e82bf116c222804100520d8492080670d2e0a6c2da8461095212f43a38261001611c437e839501ee049c09d80c920860afc78b413b9ce60afc7264127a08a0afc78c40f7a0ae39d40649054815b00ec70a80cc80cf)) (q (ReplayFast.packedGroup 6 0x53465b8011009a027c34a809d062206b41cb907100ae01fc1128f3f1ea20d3c02d407f946206ac63f8cdf00fd027e3538043094a10f465b80110ec215ac39c809f084e57041cb843106820e1c83881ff022e04340e540a58e52164400781b8813f06b404f8438814301f40218055006e01e425282b70d4e003c21e814d196e12a4008804d135a02ec049837507160e243a683df00ae0d9c79f8d9b1e0e36747a88f371f3e4b843c085eb1aea247463f407d8ca2192432a861900f2015401b8043135a129405d804d00220e2c04983750712045494a83671e7e3c1c79b807c812704a42128f4280ff1e047dd407980f2010c02a820d0d5a0adc32886532bea195402684410072552c07b40798d5a00dc021807900fe004417583dd056e195432481151b022fa40ec8eb102523d0a03fc6ad00861a7c02186ad08ba010c01b8003012643bc1c2801280f31ab41c9807f00f1024e0498bc105b60b5488d40939ef23e641678f4280ff1ab408a839280f3194432486550c2a01fc220962928c6106403c847904b101fe021801f00220f744d38799043a041403c407d853a024c0324079852e09a40324077a252377c002405580ee09ac03b86ad00860adc32a803700a9008e0218605018e008c6b0407780ee00dc0ac4077806e010c2148041029e200201bc043006e5fbc0a2807d089100de02197ef00fa00dc4b88453014a1a9c37e86972c5201da01bc0432fde124403e848508a6020c25480a1219e01fc08a97270882000c15b80790d4e00dc20c825d055209c414695a480ff01f40218491010612a4050947d00fd0286356828b011a0114328803880ff010cbf7807d090a58a402190cf08a6007c220841b04ae018c42383bd02a101e603c82cf00fd02560268ac9019631da03fc07f1d1901f6649804300225fbc00f835700fa0f7417589a680fb010cbf7801f06ae124c2548c930022013403e80d916720dac2239295028202540619645012e2aa40508fc320460c1c810409580865fbc24984a90022007c1ab8c9300fa2ce4223814101b20dac2428083012a04547f3822f04b5025602184a909265fbc00f8011192601f406c836b252a0d5c0268bc3012e095c03280a11dd501f602184a92fde007c1ab8c93002202a49c286510d521a9c49d83352ed216e403e83fb087a0e3203ec04309525fbc00f83570ca2124c05493850d4e24ecb9485910d56067c242808319260f541b5844701861ce40a281410ec208bc04a95b50166007c026830d00f902ce64980bd00861aec00882250e8254cc136911a8143010c008822509525fbc249801f06ae324c02682f3013602a49c29729033e1a9c05982bb207a41241b7903b07aa0dac050904081670044026905b1f3a0f541b590530143030c02b878118fd026e82e82bb2095025604a848506ae5fbc008804d044a0edc1e1809b088e05041a285052b6a224409c813500ae2b9204dc011087a0f541c64095890a0d5cbf780bd002201340d595a5061a352c2f083b900fa102c20e841908562f3203ec44702820d14ada8c430632050c7f482bb208101ae02689ad196e017c0d595a5061a031c7858f0d05763c1a02fc011009a08941db83c30572389402f8057160a145c581405f963a2ccc0638110808f1944a7b9421257612a201cc89d002500d620289f2802f005c19c402d805a3ef43a68fa0805b1d2c6434017809a518c00b401d9eca3de415e8f98802f00d40268207041e01240218017008e1ab4b1482b70956192437e401784864d1401a820f0092010cbf78207041a01342529401005a1bcc1f68017003a3c9c01c91e123a2477c02f8eb880730afc8d391af23623abc141812e803b1294021802d07da09cc7cc8f7b1f523ec47b38fab1cba1d34141848706120fe434c8a4a802f083c02480432fde0134252802d07da00d43799345280219541218441040e08340e2806b002e0af47b28f6b1eda1d3414181331cc60fe41b0869904ee026a00bc04d094a0fb40e2801d0e8e3d847bc8f871f021d347af924d002e3be401c961f046e1a24047406b85aa0b2479391912326462c02fc3c7025d00b602f802d05aa0b2410287512315017e1f78b69057e54fc8d9402d805a3de415e8f64805b00b43a882bd1f0500d60269463041e012402197ef009a081c17e80470df6433435996290de100b63a88f6e8027034405980e10092039402180a1023e004410697ef00fa241c252802d01ee002c00986ad0092010c04a80f308f20ada016c0b30022028408f80e10092010cbf7807d094a081c01a8e7f024600b401d806b01da017a03ec0a1023e038402180b3040e0044078842900fa106cb0f407d8166004405080e101e2010c2148041023e0124bf7807c81ef1ab405340f1841a010c24d8171004a490408f80492fde081c17e811d006a111473f804100f903b607680f117f903d60d2800b2ea103ce19580a7052a0a5c34c8136816f194426f80b681df52243478597293213ac9a287292e8610642d140e5802251f2050c0a108a6038607080112c5103860218011051a1552068c0110891028600880430142284c06880492f9a081c52c89fb2fde09349cb80c714ae115435f84051f5e5a4c7d440d18142284c52f800713f5028600880d10142522452a40a181a251bc53189fb0142297c0248a590386010c2088be513c6) (q (ReplayFast.packedGroup 6 0x411c251861908e646fc6bb961506e6468c91f815708e6012c920894902e600cc21b801f1d6101fe1c591a88003000406d82bb057e366a03ec3d707ba0f8c0aa40798b3e034a034c96d0119017e764878b0d4e02aa010c0210025016e32790a8800f001c51a40218042417a02ac007141500de01b8e6d13de1e5c00b89ec806f001c4f840358fca0772003c77f008600d400391f7150e013400b8049003a5fbc758805e806b000c021877f13b24294202804d00920074bf78f2714e627a2003c007006e00d410380d0806b00dc00380110086012400e97ef0b5200d49a2824d0cba015450086bf19b648b47dc82d523dd01560248043080a070c45281f30e261dd4a4c95351f5d00de003801100861dfc14685a6800f000c021877f00aa01e400e97ef00fa169c0348161000e0e0402d86bf1e3605c42c88fa307720f0c01b8a4d2b0501f60218079003a01540268035040e112201ad7ef13e600d46228a1880f3012402a800f0006010c3bf85a7071e0ffc0b080690bf607343b282f7049a05c406593d915aa21b401b87d50e72063c0ea824705b20b3481c40698f26287202ac0430efe07840bc805500d2498c2d383ff02c201e401b8411037e12b203cc77f0b4e078402b87bd095a104c85a406980aa000c021877f003a01a42d385e307fe5d6c209841100fe1ef401b4069809a1fbc126817102ca100438d907906ee01a202ac00303c20844026804301de012400e97ef009a010c220890721d6102c24d83b9049a26944fe40378f2629aa001c793006e000c19b8043001e164cafe85230efe281c52f838f0fca01540c3873925ca13ac5268215048e08d4ac180a303ba01ae00e97ef00f5015600195fd008600dc52f8a07071e4bbc50e877f0b2629ac20880552b060c2c1db82251bc644ec1eb83db093a26b202ac7e5066e010c00793df0d2e0ccc38f90bd03ba007437b4037800657f401b400380060154021804d286a0074bf780171d62282402fce7714f5015600180378efe2a1a001c0370f26093402184050006013400892ef2f7a2874535805188220682001c043080a2f9400140378f262f94503402d81ba418c204802d057e473c1b891da805b037404f8fa680470e6c20a82c50576369200ec01d00aa010c011802d009a016c01b87930f2e32642658eb0806f010c00e8023005a013402d8037013a1e5c758403780860074011802d009a016c02b84a9002201e401b83750f2619441928c68805b008c00e8079006e010c25280510caa0b74006805f010600b403e806b1e4e0594012849b089e016c02b836b1b960afc8ce8371234d00b616a82c9005a0e0c81c40839faa27ea035c055041a000a02fc043006e01e4252865505ba003492080510046003c00e80c1018e29641ff807d02c2059c793802511ea164c22785b90542020c0474023803a01e402a80370086007c107806b018e008c252865505ba010402f407da07e0afc828405f80860144001838f04ee2bda011c01d008601ac0638055041e003c21e805f0caa02740a6802300e23cc202fc04300aa12a4041843d003a01ac063820f003e003c03c8037135a32dc03e8651015202b419286a7014224ec02f81aa80fb010c01b807900aa26b42548011003a01ac063820f01760dd43a680571ac21ce4075406b80aa083c03c8037008601f425494f7002601ac1ba9295178501ae02a806b087a01f4107800f0caa05345e1406b80aa01ac03ec055041e007c0078079006e010c04184a9002601f4265809d135a0284ad283c31c4902869ef869701f102761bc800927bd01f6107820080d7083c8fa405b8c0a2ebc0628a06805b0b54164918a803b010c03e801d0d4e0ada00ec05b00fa01e402a80370086028400e804d002210f4178800905ba01ac25493df001a01040168f651ef23e9c7d2830901ba2aa41b58403289900b602d804300fa007416e8041001a0154050800927be12a421e806b05e200440268079006e0274016809f06d6015ca268d7519de0c141c586011e29027e06e887506e23e5a04ec05b008601f400e82dd001a0154050800927be12a421e806b05e200440268079006e0a3c201809d06d603741828aa8813b015400e80a10086016c00493df00fa0adc92082f1087a013401b805709da0eb42a383df01be17ac6d68daf25c10076a3e80a5006e01e4021809d00b6028400e82610dfa0fb4147809f0cc2030c13c82e10eee3d7a061c043038a0db41cf959f0fea209c1e483cb04ee1d341b08f5e813f027c7aa409d813a3dca052c03700aa028402d8003041e005c02186fd29a6090c34b83ed1b9e09cc6318fa88143016c1bc8042813f3d5c15e8f5c813b3e1c15e8fb080ff27e45278057000e0952035c2cb0c520ada02dc03700aa01e403e8043135a12940268011087a003c04184a9056e32dc0a686a7014202b43948591014a016c035809d0d2a02cc03f8057013d02ce7cf84fe813f10c4ad2800700fd02763b08739084e10c4ad280cf000e2f7a035c043006e01e402a84a5087a020c4d682031276007c0218cb7094a01341fe814900be03a421895a51a960c3402b85e304822f5202dc03700aa01e403e84a5008612a415b80a1015a0294353800f087a053402d801f127606c4035405b806e015403c807d094a010c04184a9056e028405680a50e521644353800f087a) (ReplayFast.packedGroup 6 0x1392003c3d7088e0134108801507c600741f283a30bd2148c36480290d5a003c17a846f0ba2089c0308053052a00ec37994cd000d00f62f4852308c6029426a402b87ba00542118029002201340b88725003e0c7c049402987ca007400783d70d92017a00dc015003a002431e9750802b006c0048029002a000c007801107ba0f5c1f180a9014605c429183370a7a164438f896d0411006e00d801480530f5c00a801b002a02bc001800f009a002422386ff0c961a1434a80290b6217ec2dd821100620d943dc833703b900a600a844700060f8c37f869700121c4c1ee83e5264e003c008804d07fa00a4018814505ee1bec012817105f63e7407f95a51a96022c1bb84be8053005400184470dfe192cb7c87570d2e1a54342897500120f7405783e5264e0044026849f0056129c108849d1f3a4dac012810120ca571c23f80ff0aea001c6a5817702664f6a00bc3e72f55005600883dd07c60f9400a8725270a00a429180170146388c29e846f0b9a0ac401e8101097500f600a8029002e0f7400880a306a2139a00bc0af002a00a439283d707ba003c223821d002e00c406b81450dfe1bec4ba807105f6062c21f8039803e01341fe8bc304ae018c032817504c605742088d74802f004402683cf2fde127c253891b2c9a3e741698a87012e39c4099902c802b00541ee8011027a00541ee8011134e02bc19f849f003e05c42a085e9008a05b40e980bd002a0f941f183d707ba004402683fd088e02940a28239002e51bc37d92fb065e01c45e182572ca610fc0c880b926b201940398d4e802b010c1ee8011002a012c010c4730dfd006e00d802100860f74008875b08e6012a010c0430cfe1d6a00dc00300860f8c1ee800f00220f444d3813d02e20bdc174400b80160ce200bc01b08a20b7c0e785cc80174d141068171004200e400b804305ba002c22c9241004a013401e801700860b74005804d11a2029c220403d8086110407b811c8073005c021802108b20134024801d05f900861068171009a00e41068171002e0134ba18020802f00fc026803d0cb2010c920849b08a6012400980170892083401297ef1d6205c42008322807f016c01ec03d001e185430c8050807b010c229806f009a241a017c4b10d12013c33a40159926003633f86fe8007000c00692db0b3e01e40178187032a4b9432587390e12003c021821507c20f74334801f011a014403d849d0056561cada400d803e00bc00190710302003400a889f0b3e031c0178079000641c4006963b07ba1c24007804323da11b439b805100f5000e00f859f12da00fc03c80552f7a0964017804308b600f40c18e6d0022000c0da80c51f39015601f802f00f2010c22d803d0b3e25b4007871d0e3e0234048805100aa06ec0c2805c80ab148c021853d0022015415a807d093e388a02ac07b2212387c240836f046501460db801c807f00f42cf896d005e01e401f841b00a20974b5e818503760a648564051883600fc01780790086116c01e81831cda167c4b6800f00a206140dd80030e3a1c7c87982b30119014601f802f00f2010c22d803d030639b4008804d07fa01547ce80ff2b4a0174012808b17aa31fc0288c5c80bb003c2cf896d007a06ec36380910ada00bc03c804308b6004438e8275093a017202ac41b005e01e4021845b0306167c4b6800f00061c7438f816902d608bc05f90f28007010c008804d1e8e127c00180552b4a0d3c112911b016a3a32001c02500860044026808b00060d7406087cb01664a2c5ea8c7f2866317201fc42d1e6500f6007803d060600fa02ec01d014500fe4178079008600bc04380111f3a39b42cf896d001e013483484a7014600740db871d004a000c1a795a501162f5402e8c648007000c1a6403d807a06b425c403d8b3e25b403c95bb03da00bc0438e6d002200fc7ce80850d2a0314a0f803d0086111c1eb8396818b39b403c8011008610f441780e3032d021602680790346001c621834b008500fe017800f007e052c432403f807e5dc40d6859f12da01e40178087001e0c4483481730e3e14f404880850086127c03e89aa810b05bc008403581820894042402f8022010c03c875b046a032c4d380c526921cdc39983d12686007c007804d0d1a3604048834f069200bc0018055216a024c01a8c9881974d24399932b0eb6007c1af859f0195031603c875b26921ccc9959343003e0d7c2cf80c501970dac91f8015001a031e12481ba818b010c3ad82350e6e0f443468011134e001c021800f009a569404880c1005e024a03cd3df28221ccc34b8079001e03e2061c1710a8206c205ac27121ed00ce004801100960f7401940b183ce53e41c640ad816a02c2055cc1308c64ae2054c0111c460f740fa408f8a465c32041c01104fe00bc03d404b8636012c16c808f21e100ce00480111aee00cc04140a381463e72025c04b10e902960f580a480ef007c0b8400581ce01dc850836f03d60012052c1db1c61028e051964d11c6446416c83712c1d028e16882d31f460dbc176407787120dcc03b409f934e0042047c08f07160dc48e7408fa0ba0dcc8264083896e0e2c808903880ff004438d80248097012c7cb83711f4d012e1c5837f1f1500ce0048011006601fc80882c100963efa03fc009006600448158f0b00970e2c6bb403380220afc16c91c100fe)))) (q (q (ReplayFast.packedGroup 5 0x53d403f402f800e01ec00e86c9004e1b0c4d682c7002201341fe81710056095c5e183c50772018c02b84191aea178c3b2802f0e2653e4a10877d07f622dc0e0949e805f0134003807b003a1b0c36481710056009c4d6801104ae0ee403185e9001e0354484815729e2014471d855d0abe00ba014c0b70039009e007841f0299006e21b807e802f05142234015a9f200acba140078086004402683fd002a1ab41f1801d000e02bc6498a3f09b2138426f83dd07ca105c754878b004e194464285cd0bf615b42b4801b0312150c1e7815b003e01c4223819b0056091c12b95cb002e2f0c03180c90bc60ee420889851aa216046ba401b802a001c1f180af07ca0f740138725003600ea013c01d09b2138475484df19264bec04f801b80ee127a003c007002a00a41f2801d001e0f741eb86c9007600f400482d72ea203d400d804125e6009403f8027036e1c442af8573037600440268bc300c6026412b403d800e00ec1ee8015005200440268f9d178600f40328225069e3bac543801f04ad00f600a801d000e00ec1ee8011134e1c942f486c9011e3e741eb844700520f941f186ad009a419401e801f11ea2a1c26a8131025648ec6cb403d80220f741eb804d04ae025c01e846f25e6018c1dc902705a23c4201ec22105a2366201dc3d7002a007436483dd00521ab435d800f00220134001809d00b206344d38f9d0e2600ac0128c9f006e00d434b82970ec2594c18b86fc806f00940018011009a0ff41128ef5069e389401b808b1152070c25f4035804a01341fe95a5061a022c6c785ad012900ae007802a800f005400e86ad001e001c364800302e200ae19b859100d1001e00a842300520f9400e86ad002201341ee83d70d92111c01585230bd2001c2fd81ff040611bc482822b00764fd401a82ef012500d6008804d0e46509c39e825d178600d4032403b888e080c0ff801508461ab401d8f370f0a492c1d894d280770a541e6803a800f005400e802b0bd20f742118011000e16ec07e80a4800f0054003801f0f32069448283e3003a0f9401583a30bd2148c36483d707ba00a4356800f09aa00fc979804925f6509cb2f803c809315742af85390e22023485e94ea807f00541f2802b0a4600741f184d50d5a0f741eb8007003e0124482802900e20e8c211803f0a72594c0618038807f00742f485230d924bec39194270e0a00fa024c90502a64cdc71d83ad079a052201fc01d00e2013427c857504ba11fc01c8497054e019201ec52325e6540499b942e800f005400e802b0bd20f5c22386c907ba108c1f283e30022013410881ad035e069c01e8723284e14fc38280070b76) (q (ReplayFast.packedGroup 4 0x2414bab846d02a600ac04080170c3218843128027015a10f420d841903f22aa437882ac802f00a400092b902e20d5c958846d03a60114bab8153005600c401a8615009e4334013826703de01c400b8019007100d6000802906ae4ac495c817103a60114bab8153005600c42f48007001e0044028823f2706458a018c5e9001e00442dd80a5284e14fc11d402b800e004401585bd03e205ba015c3370b22003c16181bc80530004003800f002200ac35d801d0d92137c36180270062082c181818d0052269c642803503de10f46e44035804a013464f80350d2e5c9c00b8c468053007427084d907c200a41ef83e8806b00447ce89a70e2600dc01a4031803a1b240138011009a025c12b8031087a02c2018c04d1786007427084df017a00441fe81d50f9e1f14778803125fa150c05b85772ca62dbc0314031804a01fc4bb402b800e004470f827f011231441b891090e1200ac017d3830e4500ae008804d249201d492480071c3e00441b8910907be0f842238001001e01342c8896d00560844018801701420bdc6bf830c805717ec101849c8003001c4d6807b0022013400e86c30d92009c000801502e200ac12b83c300c9005600389ad00f600441cb801507310006003807b003a1b24361802300020044017839707c20f7c00a84d50176) (ReplayFast.packedGroup 3 0x6600f80070022137c23684e108c6009403f951702ce026c8184017800e159c2b285c500da013c10a40058eda189429386190002000c003804d003e009c00285b90b7e0f7c1ec81d1088e006400a8017034e13e403140198006004424083cf00ce269a00bc9ad22e20e7465b40058c320004013876d0a4e001c0028709002e01ec01180bb09aa006a00bc003009a2f0c00f8011002e16c400c84df08c602ac012807f02ce370a00cc0070022387c8ac8775071237ba00bc0072576020a002c00100061db4293800700220fec21e80cd135600140b780468003001c0078011009a0004014804503a64ac495c817106ae))) (q (ReplayFast.packedGroup 2 0xf540164003808600040108001001a00ca000c04300060004003801f00d5000e0008003000a0054a7b802e802b00040038011003e005470f916322b20f841c48233010500560008003000a001c008804d0d861b240138bc30032008c1ba80150832003c002800100a2061c1338743088e005c127825316a5) (q (ReplayFast.packedGroup 1 0xc021800906f210a42118c93000e004400e93df0c7a09f403f802502ce412c78f82bf20b9001600080030caa003c0a680430012108c64980070022) (ReplayFast.packedGroup 0 0x16004c10080050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35501 : (runProg 6 (evenMask 217) (s35501,get4 s35501 0) p35501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6367 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h88 h90 h92 h93 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35501 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R Z7139 u104 104),(R u1 Z3 1)⟩,⟨Z810,(R Z4760 u78 78),Z7698,Z810⟩,⟨(R u62 Z1537 62),(R Z5242 u90 90),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨Z2474,Z6367,Z2474,Z2474⟩⟩,⟨⟨Z172,Z3759,(R Z7272 u104 104),Z172⟩,⟨Z1005,Z4889,Z1005,Z1005⟩,⟨Z1837,Z5416,Z1837,Z1837⟩,⟨(R Z2653 u56 56),(R (R Z6767 u16 16) u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z333,(R Z4122 u78 78),Z7406,Z333⟩,⟨Z1148,(R Z4990 u90 90),Z1148,Z1148⟩,⟨(R Z2043 u104 104),(R Z5624 u90 90),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2893,(R Z6895 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z542 107),(R Z4436 u90 90),Z7536,(R u107 Z542 107)⟩,⟨Z1318,(R Z5110 u78 78),Z1318,Z1318⟩,⟨(R u43 Z2247 43),Z5978,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3220 64),(R (R Z6976 u88 88) u104 104),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3581,Z7189,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4783,(R Z7745 u92 92),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1603 96),Z5291,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2512 113),Z6442,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z194,Z3830,(R Z7305 u16 16),Z194⟩,⟨(R Z1063 u29 29),(R Z4916 u78 78),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R Z1885 u104 104),Z5449,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u49 Z2682 49),Z6797,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,(R Z4172 u78 78),(R (R Z7428 u88 88) u104 104),Z354⟩,⟨Z1164,Z5035,Z1164,Z1164⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5681,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2993 u126 126),(R Z6917 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z589,Z4510,Z7583,Z589⟩,⟨Z1365,(R Z5157 u78 78),Z1365,Z1365⟩,⟨Z2294,Z6052,Z2294,Z2294⟩,⟨Z3326,(R Z6996 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,Z7219,(R u65 Z64 65)⟩,⟨Z957,Z4808,Z957,Z957⟩,⟨(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),Z5326,(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128)⟩,⟨(R u49 Z2529 49),(R Z6556 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z261,Z3883,(R Z7329 u16 16),Z261⟩,⟨Z1099,(R Z4939 u90 90),Z1099,Z1099⟩,⟨Z1955,Z5498,Z1955,Z1955⟩,⟨(R Z2757 u56 56),(R Z6824 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z381,(R Z4263 u90 90),(R Z7449 u92 92),Z381⟩,⟨(R Z1196 u88 88),(R Z5064 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2202,Z5795,Z2202,Z2202⟩,⟨(R u107 Z3044 107),Z6935,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z618,Z4656,Z7628,Z618⟩,⟨Z1423,(R Z5182 u78 78),Z1423,Z1423⟩,⟨(R u109 Z2322 109),Z6216,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3432,(R Z7037 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3694,Z7239,(R u65 Z125 65)⟩,⟨Z989,(R Z4835 u90 90),Z989,Z989⟩,⟨Z1771,Z5362,Z1771,Z1771⟩,⟨(R u49 Z2588 49),(R Z6725 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z296,Z4048,(R Z7366 u16 16),Z296⟩,⟨Z1115,Z4965,Z1115,Z1115⟩,⟨Z1989,Z5563,Z1989,Z1989⟩,⟨(R u120 Z2818 120),(R Z6850 u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z471,Z4349,(R Z7503 u88 88),Z471⟩,⟨(R Z1276 u29 29),(R Z5087 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u107 Z2230 107),Z5829,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6959 u88 88),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z724,Z4737,(R (R Z7654 u88 88) u104 104),Z724⟩,⟨(R u93 Z1499 93),Z5214,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),(R Z6310 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3467,Z7079,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3545,(R Z7146 u104 104),(R u65 Z19 65)⟩,⟨(R u96 Z820 96),(R Z4765 u78 78),Z7714,(R u96 Z820 96)⟩,⟨(R u96 (R u93 Z1547 93) 96),Z5250,(R u96 (R u93 Z1547 93) 96),(R u96 (R u93 Z1547 93) 96)⟩,⟨(R (R Z2485 u104 104) u128 128),Z6406,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨Z178,Z3764,Z7285,Z178⟩,⟨Z1009,Z4897,Z1009,Z1009⟩,⟨Z1853,Z5424,Z1853,Z1853⟩,⟨(R u120 Z2661 120),Z6779,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z340,(R Z4136 u78 78),Z7412,Z340⟩,⟨Z1152,Z4999,Z1152,Z1152⟩,⟨Z2048,(R Z5631 u90 90),Z2048,Z2048⟩,⟨(R u113 Z2928 113),Z6903,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4450 u90 90),(R Z7567 u88 88),(R u107 Z551 107)⟩,⟨Z1322,(R (R Z5118 u78 78) u90 90),Z1322,Z1322⟩,⟨(R u43 Z2251 43),(R Z5992 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3258 u128 128),(R Z6980 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3598,Z7193,(R u1 Z36 1)⟩,⟨Z905,Z4790,(R Z7776 u104 104),Z905⟩,⟨(R u96 Z1607 96),Z5298,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2517 113),(R Z6458 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3866,(R Z7311 u16 16),(R u1 Z206 1)⟩,⟨(R Z1068 u29 29),Z4922,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R Z1889 u104 104),Z5476,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u113 Z2712 113),Z6801,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z360,(R Z4204 u90 90),(R Z7434 u92 92),Z360⟩,⟨Z1173,Z5041,Z1173,Z1173⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5687,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z6922 u16 16) u92 92),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z593,Z4598,(R Z7593 u92 92),Z593⟩,⟨Z1385,(R Z5164 u78 78),Z1385,Z1385⟩,⟨(R u45 Z2308 45),Z6068,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3353,Z7002,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,Z7224,(R u65 Z68 65)⟩,⟨Z967,Z4814,Z967,Z967⟩,⟨(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),Z5335,(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128)⟩,⟨(R u113 Z2549 113),Z6594,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z269,Z3976,(R (R Z7334 u16 16) u88 88),Z269⟩,⟨Z1103,Z4947,Z1103,Z1103⟩,⟨Z1964,(R Z5509 u90 90),Z1964,Z1964⟩,⟨(R u120 Z2772 120),(R Z6833 u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4280,(R Z7455 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1202,(R Z5068 u78 78),Z1202,Z1202⟩,⟨Z2206,Z5802,Z2206,Z2206⟩,⟨Z3061,Z6939,Z3061,Z3061⟩⟩,⟨⟨(R u109 Z657 109),Z4676,(R Z7636 u88 88),(R u109 Z657 109)⟩,⟨(R Z1434 u32 32),Z5193,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u109 Z2326 109),(R Z6244 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3439,Z7049,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,Z7246,(R u65 Z130 65)⟩,⟨Z993,Z4843,Z993,Z993⟩,⟨Z1779,Z5391,Z1779,Z1779⟩,⟨(R u113 Z2605 113),(R Z6736 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z4060,(R Z7373 u16 16),Z300⟩,⟨Z1129,Z4971,Z1129,Z1129⟩,⟨(R Z1993 u104 104),Z5572,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u120 Z2822 120),Z6854,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z489,Z4358,(R Z7512 u92 92),Z489⟩,⟨(R u93 Z1293 93),(R Z5093 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2235 107),Z5840,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3145 109),Z6963,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z749 u16 16),Z4743,(R Z7658 u88 88),(R Z749 u16 16)⟩,⟨(R u93 Z1506 93),Z5221,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2360 109),Z6320,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3493,Z7092,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,(R Z7174 u16 16),(R u65 Z23 65)⟩,⟨(R Z825 u78 78),Z4770,Z7728,(R Z825 u78 78)⟩,⟨Z1591,Z5277,Z1591,Z1591⟩,⟨(R u49 Z2495 49),Z6418,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z186,Z3799,(R (R Z7295 u16 16) u88 88),Z186⟩,⟨Z1025,(R Z4906 u78 78),Z1025,Z1025⟩,⟨Z1862,Z5430,Z1862,Z1862⟩,⟨(R u120 Z2667 120),(R Z6783 u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z346,(R Z4144 u78 78),(R Z7417 u104 104),Z346⟩,⟨Z1156,Z5023,Z1156,Z1156⟩,⟨Z2054,(R Z5638 u90 90),Z2054,Z2054⟩,⟨Z2942,(R Z6907 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z558 107),(R Z4466 u90 90),(R Z7571 u88 88),(R u107 Z558 107)⟩,⟨Z1326,(R (R Z5124 u78 78) u90 90),Z1326,Z1326⟩,⟨(R u107 Z2271 107),(R Z6007 u104 104),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6985,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3609,Z7200,(R u1 Z40 1)⟩,⟨Z925,Z4794,(R Z7783 u104 104),Z925⟩,⟨(R u93 Z1611 93),Z5306,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2521 113),(R Z6496 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R (R Z7320 u16 16) u88 88),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z4929,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1924 109),Z5483,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),Z6810,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z369,Z4232,(R Z7438 u104 104),Z369⟩,⟨Z1188,Z5048,Z1188,Z1188⟩,⟨Z2177,Z5695,Z2177,Z2177⟩,⟨(R u43 Z3018 43),(R (R Z6926 u16 16) u104 104),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z606,Z4618,(R Z7599 u104 104),Z606⟩,⟨(R Z1409 u92 92),(R Z5169 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2313 109),Z6112,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,Z7006,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3675,(R Z7229 u88 88),Z88⟩,⟨Z979,Z4823,Z979,Z979⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5346 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),Z6716,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z277,Z3996,(R (R Z7338 u16 16) u88 88),Z277⟩,⟨Z1107,(R Z4953 u90 90),Z1107,Z1107⟩,⟨Z1968,(R Z5515 u90 90),Z1968,Z1968⟩,⟨Z2787,(R Z6839 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z414 1),Z4302,Z7459,(R u1 Z414 1)⟩,⟨(R Z1222 u32 32),(R Z5074 u78 78),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u43 Z2216 43),Z5815,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 Z3070 64),Z6943,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4700,(R (R Z7643 u88 88) u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1438 u32 32),Z5200,(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u45 Z2330 45),(R (R Z6256 u16 16) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3455,(R Z7060 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z160,Z3719,(R (R Z7251 u92 92) u104 104),Z160⟩,⟨Z997,Z4868,Z997,Z997⟩,⟨Z1784,Z5397,Z1784,Z1784⟩,⟨(R u113 Z2616 113),Z6749,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z310,Z4088,(R (R Z7386 u16 16) u104 104),Z310⟩,⟨Z1139,Z4978,Z1139,Z1139⟩,⟨Z2006,Z5580,Z2006,Z2006⟩,⟨Z2839,(R Z6870 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4372 u90 90),(R Z7526 u92 92),(R (R Z508 u78 78) u90 90)⟩,⟨Z1310,(R Z5099 u78 78),Z1310,Z1310⟩,⟨(R u107 Z2239 107),Z5856,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 (R u62 Z3160 62) 64),Z6967,(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨Z767,Z4750,(R Z7680 u88 88),Z767⟩,⟨(R u93 Z1513 93),Z5230,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6342,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3500,(R Z7109 u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R (R Z7178 u16 16) u92 92),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4776,(R Z7737 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 (R u93 Z1599 93) 96),Z5284,(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,⟨(R u113 Z2508 113),Z6430,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z190,Z3813,(R Z7299 u16 16),Z190⟩,⟨(R Z1038 u88 88),(R Z4912 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1877,(R Z5438 u90 90),Z1877,Z1877⟩,⟨(R u120 Z2673 120),Z6789,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z350,(R Z4164 u78 78),(R Z7423 u88 88),Z350⟩,⟨Z1160,Z5029,Z1160,Z1160⟩,⟨Z2062,(R Z5646 u90 90),Z2062,Z2062⟩,⟨Z2962,Z6912,Z2962,Z2962⟩⟩,⟨⟨Z579,Z4494,(R Z7576 u88 88),Z579⟩,⟨Z1333,(R Z5132 u78 78),Z1333,Z1333⟩,⟨(R u107 Z2275 107),Z6036,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3317,(R Z6992 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R Z7215 u88 88),(R u1 Z44 1)⟩,⟨(R Z933 u90 90),Z4801,Z7792,(R Z933 u90 90)⟩,⟨Z1615,Z5319,Z1615,Z1615⟩,⟨(R u49 Z2525 49),Z6528,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3879,(R Z7325 u16 16),(R u65 Z237 65)⟩,⟨Z1095,Z4934,Z1095,Z1095⟩,⟨(R u109 Z1936 109),Z5491,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2731,(R Z6820 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R Z377 u16 16),Z4252,(R Z7444 u92 92),(R Z377 u16 16)⟩,⟨Z1192,(R Z5058 u78 78),Z1192,Z1192⟩,⟨Z2197,Z5706,Z2197,Z2197⟩,⟨(R u107 Z3035 107),(R Z6930 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z614 u92 92),Z4632,Z7603,(R Z614 u92 92)⟩,⟨Z1416,(R Z5175 u78 78),Z1416,Z1416⟩,⟨(R u109 Z2317 109),Z6152,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3393,Z7018,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,(R Z7234 u88 88),(R u65 Z115 65)⟩,⟨Z984,(R Z4830 u90 90),Z984,Z984⟩,⟨Z1755,Z5354,Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z6720,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z4024,(R (R Z7343 u16 16) u92 92),Z289⟩,⟨Z1111,Z4959,Z1111,Z1111⟩,⟨Z1979,Z5526,Z1979,Z1979⟩,⟨(R Z2812 u56 56),(R Z6844 u92 92),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z455,(R Z4320 u90 90),Z7484,Z455⟩,⟨(R (R Z1226 u32 32) u56 56),(R Z5080 u78 78),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨(R u107 Z2226 107),Z5822,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3099 u128 128),Z6948,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4733 u78 78),(R (R Z7648 u88 88) u92 92),(R Z694 u16 16)⟩,⟨(R u93 Z1495 93),Z5207,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R Z6302 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3462,Z7069,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z164,Z3735,Z7261,Z164⟩,⟨Z1001,Z4878,Z1001,Z1001⟩,⟨(R u107 Z1819 107),Z5405,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2649 u56 56),Z6755,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z329,Z4104,Z7400,Z329⟩,⟨(R Z1143 u88 88),(R Z4984 u90 90),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2021,(R Z5595 u90 90),Z2021,Z2021⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6889 u88 88),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4392,Z7532,(R u43 Z519 43)⟩,⟨Z1314,(R Z5106 u78 78),Z1314,Z1314⟩,⟨(R u43 Z2243 43),Z5958,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R (R Z6972 u88 88) u92 92),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨Z775,(R Z4754 u78 78),(R Z7689 u92 92),Z775⟩,⟨(R u93 Z1517 93),(R Z5238 u90 90),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6356 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3506,Z7124,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3522,Z7140,(R u1 Z8 1)⟩,⟨(R u96 Z811 96),(R Z4761 u78 78),Z7703,(R u96 Z811 96)⟩,⟨(R u62 Z1538 62),(R Z5244 u90 90),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6368,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z173,Z3760,Z7274,Z173⟩,⟨Z1006,Z4891,Z1006,Z1006⟩,⟨Z1844,(R Z5418 u90 90),Z1844,Z1844⟩,⟨(R Z2654 u56 56),(R (R Z6769 u16 16) u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z334,(R Z4124 u78 78),Z7408,Z334⟩,⟨Z1149,Z4993,Z1149,Z1149⟩,⟨(R Z2044 u104 104),(R Z5626 u90 90),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u49 Z2902 49),Z6899,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4440 u90 90),Z7537,(R u107 Z545 107)⟩,⟨Z1319,(R Z5112 u78 78),Z1319,Z1319⟩,⟨(R u43 Z2248 43),(R Z5984 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3237,(R Z6977 u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,(R Z7190 u88 88),(R u65 Z32 65)⟩,⟨Z883,Z4784,(R Z7746 u92 92),Z883⟩,⟨(R u96 Z1604 96),Z5292,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2513 113),(R Z6452 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3854,(R Z7307 u16 16),(R u1 Z195 1)⟩,⟨(R Z1064 u29 29),(R Z4918 u78 78),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R Z1886 u104 104),Z5451,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u49 Z2688 49),Z6798,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z356,(R Z4180 u78 78),(R Z7429 u88 88),Z356⟩,⟨Z1166,Z5036,Z1166,Z1166⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5682,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2994 u90 90) u126 126),(R Z6919 u16 16),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4512,Z7584,(R Z590 u16 16)⟩,⟨Z1368,(R Z5159 u78 78),Z1368,Z1368⟩,⟨(R u45 Z2299 45),(R Z6054 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,(R Z6997 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,Z7220,(R u65 Z65 65)⟩,⟨Z958,Z4810,Z958,Z958⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),Z5328,(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,⟨(R u49 Z2530 49),(R Z6560 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z262,Z3884,(R Z7330 u16 16),Z262⟩,⟨Z1100,Z4940,Z1100,Z1100⟩,⟨Z1956,Z5500,Z1956,Z1956⟩,⟨(R u120 Z2763 120),(R Z6825 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z384,(R Z4264 u90 90),(R Z7450 u92 92),Z384⟩,⟨(R Z1197 u88 88),(R Z5065 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2203,Z5796,Z2203,Z2203⟩,⟨(R u107 Z3045 107),(R Z6936 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4664,Z7630,(R u45 Z622 45)⟩,⟨Z1427,(R Z5184 u78 78),Z1427,Z1427⟩,⟨(R u109 Z2323 109),Z6228,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3433,Z7038,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,Z7240,(R u65 Z126 65)⟩,⟨Z990,(R Z4837 u90 90),Z990,Z990⟩,⟨Z1774,Z5384,Z1774,Z1774⟩,⟨(R u113 Z2602 113),Z6726,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4052 u78 78),(R Z7367 u16 16),(R Z297 u78 78)⟩,⟨Z1126,(R Z4966 u90 90),Z1126,Z1126⟩,⟨(R Z1990 u104 104),Z5565,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u120 Z2819 120),Z6851,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z472,Z4350,(R (R Z7506 u88 88) u104 104),Z472⟩,⟨Z1278,(R Z5088 u78 78),Z1278,Z1278⟩,⟨(R u107 Z2232 107),Z5831,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6960,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4738 u90 90),(R Z7655 u88 88),(R Z746 u16 16)⟩,⟨(R u93 Z1500 93),Z5216,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6312 u92 92),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3488,(R Z7083 u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,Z7148,(R u65 Z20 65)⟩,⟨Z821,(R Z4767 u78 78),(R Z7718 u104 104),Z821⟩,⟨Z1572,Z5253,Z1572,Z1572⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z6410 u92 92),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨Z179,Z3793,Z7288,Z179⟩,⟨Z1012,Z4902,Z1012,Z1012⟩,⟨Z1856,Z5425,Z1856,Z1856⟩,⟨Z2663,Z6780,Z2663,Z2663⟩⟩,⟨⟨Z343,(R (R Z4138 u78 78) u90 90),(R Z7413 u92 92),Z343⟩,⟨Z1153,Z5001,Z1153,Z1153⟩,⟨Z2050,(R Z5633 u90 90),Z2050,Z2050⟩,⟨(R u113 Z2930 113),Z6904,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4452 u90 90),(R (R Z7568 u88 88) u92 92),(R u107 Z554 107)⟩,⟨Z1323,(R (R Z5119 u78 78) u90 90),Z1323,Z1323⟩,⟨(R u43 Z2252 43),Z5994,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3260 u128 128),(R Z6982 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3601,Z7194,(R u1 Z37 1)⟩,⟨Z906,Z4791,Z7777,Z906⟩,⟨(R u96 Z1608 96),Z5300,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2518 113),(R Z6460 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R (R Z7314 u16 16) u104 104),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),Z4923,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1890,Z5478,Z1890,Z1890⟩,⟨(R u113 Z2713 113),(R Z6806 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z363,Z4220,Z7435,Z363⟩,⟨Z1185,Z5042,Z1185,Z1185⟩,⟨Z2155,Z5690,Z2155,Z2155⟩,⟨(R (R Z2998 u90 90) u126 126),(R Z6923 u16 16),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨Z596,Z4600,(R Z7595 u92 92),Z596⟩,⟨Z1397,(R Z5165 u78 78),Z1397,Z1397⟩,⟨(R u45 Z2310 45),Z6088,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3357,(R Z7003 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,Z7225,(R u65 Z69 65)⟩,⟨Z969,Z4817,Z969,Z969⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5337,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),Z6713,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z270,(R Z3980 u78 78),(R (R Z7335 u16 16) u88 88),Z270⟩,⟨Z1104,Z4949,Z1104,Z1104⟩,⟨Z1965,(R Z5512 u90 90),Z1965,Z1965⟩,⟨(R u120 Z2773 120),Z6834,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4288,Z7456,(R (R Z403 u88 88) u104 104)⟩,⟨Z1204,(R Z5070 u78 78),Z1204,Z1204⟩,⟨(R u43 Z2212 43),Z5804,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u64 Z3063 64),(R Z6940 u104 104),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4682,(R Z7638 u88 88),(R u109 Z659 109)⟩,⟨(R Z1435 u32 32),Z5194,(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u109 Z2327 109),(R (R Z6248 u16 16) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3451,(R Z7054 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3713,(R Z7248 u92 92),Z141⟩,⟨Z994,Z4844,Z994,Z994⟩,⟨Z1780,Z5392,Z1780,Z1780⟩,⟨(R u113 Z2612 113),Z6739,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z307,Z4064,(R Z7380 u16 16),Z307⟩,⟨Z1130,Z4972,Z1130,Z1130⟩,⟨Z1994,Z5574,Z1994,Z1994⟩,⟨(R u120 Z2823 120),(R Z6857 u104 104),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z500,Z4360,(R Z7522 u92 92),Z500⟩,⟨(R Z1304 u90 90),(R Z5094 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2236 107),Z5842,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6964,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z750,Z4745,(R Z7663 u88 88),Z750⟩,⟨(R u93 Z1507 93),(R Z5222 u90 90),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6332,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3495,Z7098,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3555,(R Z7175 u16 16),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4771 u90 90),(R Z7734 u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1592,Z5279,Z1592,Z1592⟩,⟨(R u49 Z2496 49),Z6420,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z187,Z3800,(R Z7296 u16 16),Z187⟩,⟨Z1031,(R Z4907 u78 78),Z1031,Z1031⟩,⟨Z1863,(R Z5431 u90 90),Z1863,Z1863⟩,⟨Z2669,Z6784,Z2669,Z2669⟩⟩,⟨⟨Z347,(R Z4154 u78 78),Z7418,Z347⟩,⟨Z1157,Z5024,Z1157,Z1157⟩,⟨Z2056,(R Z5640 u90 90),Z2056,Z2056⟩,⟨Z2946,Z6908,Z2946,Z2946⟩⟩,⟨⟨Z559,(R Z4468 u90 90),(R (R Z7572 u88 88) u104 104),Z559⟩,⟨Z1327,(R (R Z5126 u78 78) u90 90),Z1327,Z1327⟩,⟨(R u107 Z2272 107),(R Z6008 u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6987,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3610,(R Z7203 u88 88),(R u1 Z41 1)⟩,⟨(R Z930 u90 90),Z4796,(R Z7784 u104 104),(R Z930 u90 90)⟩,⟨(R u93 Z1612 93),Z5311,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨Z2522,Z6504,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z231 65),Z3876,(R (R Z7322 u16 16) u92 92),(R u65 Z231 65)⟩,⟨(R u93 Z1083 93),Z4930,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1925 109),Z5485,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),(R Z6812 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z372,Z4234,Z7440,Z372⟩,⟨Z1189,Z5050,Z1189,Z1189⟩,⟨Z2178,Z5697,Z2178,Z2178⟩,⟨(R u107 Z3028 107),(R Z6927 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z609,Z4620,Z7600,Z609⟩,⟨(R Z1410 u92 92),(R Z5171 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2314 109),Z6118,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3378,Z7007,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3679,(R Z7230 u88 88),(R u1 Z89 1)⟩,⟨Z980,Z4825,Z980,Z980⟩,⟨Z1731,(R Z5347 u90 90),Z1731,Z1731⟩,⟨(R u113 Z2554 113),Z6717,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z283,Z4014,(R (R Z7339 u16 16) u88 88),Z283⟩,⟨Z1108,Z4954,Z1108,Z1108⟩,⟨Z1969,(R Z5516 u90 90),Z1969,Z1969⟩,⟨Z2807,(R Z6840 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z434 65),Z4304,Z7464,(R u65 Z434 65)⟩,⟨(R (R Z1223 u32 32) u56 56),(R (R Z5075 u78 78) u90 90),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨(R u43 Z2223 43),Z5817,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3076,Z6944,Z3076,Z3076⟩⟩,⟨⟨Z688,Z4708,(R (R Z7644 u88 88) u92 92),Z688⟩,⟨(R Z1439 u32 32),Z5202,(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u45 Z2331 45),Z6296,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3456,(R (R Z7062 u16 16) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z161,Z3721,(R Z7253 u92 92),Z161⟩,⟨Z998,Z4870,Z998,Z998⟩,⟨(R u43 Z1789 43),Z5398,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),Z6751,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z320,Z4092,(R Z7392 u16 16),Z320⟩,⟨Z1140,(R Z4979 u90 90),Z1140,Z1140⟩,⟨Z2017,Z5585,Z2017,Z2017⟩,⟨(R u120 Z2867 120),(R Z6871 u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4374,(R Z7527 u92 92),(R (R Z510 u78 78) u90 90)⟩,⟨Z1311,(R Z5101 u78 78),Z1311,Z1311⟩,⟨(R u107 Z2240 107),Z5861,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 Z3167 62),Z6968,(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩,⟨⟨Z772,(R Z4751 u78 78),(R Z7683 u88 88),Z772⟩,⟨(R u93 Z1514 93),Z5232,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6344,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3501,(R (R Z7112 u88 88) u104 104),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7184 u16 16),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4778,(R Z7738 u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 (R u93 Z1600 93) 96),Z5285,(R u96 (R u93 Z1600 93) 96),(R u96 (R u93 Z1600 93) 96)⟩,⟨(R u113 Z2509 113),Z6434,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z191,Z3816,(R (R Z7301 u16 16) u104 104),Z191⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4913 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1879,(R Z5440 u90 90),Z1879,Z1879⟩,⟨Z2674,Z6793,Z2674,Z2674⟩⟩,⟨⟨Z351,(R Z4166 u78 78),(R (R Z7424 u88 88) u92 92),Z351⟩,⟨Z1161,Z5030,Z1161,Z1161⟩,⟨Z2064,(R Z5651 u90 90),Z2064,Z2064⟩,⟨(R u62 Z2965 62),Z6913,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z586 u16 16),Z4496,(R Z7578 u92 92),(R Z586 u16 16)⟩,⟨Z1360,(R Z5133 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2276 107),Z6042,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3318,(R Z6993 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7216,(R u1 Z45 1)⟩,⟨(R Z934 u90 90),Z4804,Z7815,(R Z934 u90 90)⟩,⟨Z1617,Z5321,Z1617,Z1617⟩,⟨(R u49 Z2526 49),(R Z6534 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R (R Z7326 u16 16) u104 104),(R u65 Z239 65)⟩,⟨Z1096,Z4936,Z1096,Z1096⟩,⟨Z1939,Z5493,Z1939,Z1939⟩,⟨Z2734,(R Z6821 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R Z378 u16 16),Z4254,(R Z7445 u92 92),(R Z378 u16 16)⟩,⟨Z1193,(R Z5059 u78 78),Z1193,Z1193⟩,⟨Z2199,Z5790,Z2199,Z2199⟩,⟨(R u107 Z3037 107),Z6932,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z615 u92 92),Z4640,Z7608,(R Z615 u92 92)⟩,⟨Z1417,(R Z5177 u78 78),Z1417,Z1417⟩,⟨(R u109 Z2319 109),Z6176,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3395,(R Z7024 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R Z7235 u88 88),(R u65 Z116 65)⟩,⟨Z985,(R Z4831 u90 90),Z985,Z985⟩,⟨Z1756,Z5357,Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R Z6721 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z292,Z4032,(R (R Z7357 u16 16) u92 92),Z292⟩,⟨Z1112,Z4960,Z1112,Z1112⟩,⟨Z1986,Z5553,Z1986,Z1986⟩,⟨(R u120 Z2815 120),(R Z6845 u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z459,Z4324,(R Z7489 u88 88),Z459⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z5082 u78 78),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨(R u107 Z2227 107),Z5823,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6949 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4734,(R (R Z7650 u88 88) u92 92),(R Z695 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5209 u90 90),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6304 u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3463,Z7071,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z165,Z3741,Z7262,Z165⟩,⟨Z1002,Z4880,Z1002,Z1002⟩,⟨(R u107 Z1827 107),Z5407,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2650 u56 56),(R Z6758 u104 104),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z330,Z4112,(R Z7401 u92 92),Z330⟩,⟨(R Z1144 u88 88),(R Z4985 u90 90),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2022,(R Z5597 u90 90),Z2022,Z2022⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R Z6891 u92 92),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u43 Z521 43),Z4404,(R Z7533 u104 104),(R u43 Z521 43)⟩,⟨Z1315,(R Z5107 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2244 43),Z5960,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u62 Z3176 62),(R Z6973 u88 88),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z776,(R (R Z4755 u78 78) u90 90),(R (R Z7691 u92 92) u104 104),Z776⟩,⟨(R u93 Z1518 93),(R Z5239 u90 90),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6364 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3510,(R Z7128 u92 92),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3524,Z7141,(R u1 Z9 1)⟩,⟨Z812,(R Z4762 u78 78),(R Z7712 u104 104),Z812⟩,⟨(R u62 Z1539 62),(R Z5246 u90 90),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R Z2483 u104 104),(R Z6402 u88 88),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z175,Z3761,Z7276,Z175⟩,⟨Z1007,Z4893,Z1007,Z1007⟩,⟨Z1849,Z5422,Z1849,Z1849⟩,⟨(R u120 Z2659 120),(R (R Z6773 u16 16) u104 104),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z335,(R Z4128 u78 78),Z7409,Z335⟩,⟨Z1150,Z4994,Z1150,Z1150⟩,⟨(R Z2046 u104 104),(R Z5627 u90 90),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u113 Z2921 113),(R Z6901 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4444 u90 90),(R Z7546 u104 104),(R u107 Z547 107)⟩,⟨Z1320,(R Z5114 u78 78),Z1320,Z1320⟩,⟨(R u43 Z2249 43),Z5988,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3248,(R Z6978 u88 88),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3583,Z7191,(R u65 Z34 65)⟩,⟨Z894,Z4785,(R Z7764 u92 92),Z894⟩,⟨(R u96 Z1605 96),Z5293,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2515 113),(R (R Z6454 u88 88) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3860,(R (R Z7308 u16 16) u88 88),(R u1 Z200 1)⟩,⟨Z1065,(R Z4920 u78 78),Z1065,Z1065⟩,⟨Z1887,Z5453,Z1887,Z1887⟩,⟨(R u49 Z2694 49),Z6799,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z357,(R Z4186 u78 78),(R Z7430 u88 88),Z357⟩,⟨Z1167,Z5037,Z1167,Z1167⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5684,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2995 u90 90) u126 126),(R (R Z6920 u16 16) u88 88),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4592,Z7586,(R Z591 u16 16)⟩,⟨Z1371,(R Z5160 u78 78),Z1371,Z1371⟩,⟨(R u45 Z2301 45),(R Z6056 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3351,(R Z6998 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3652,Z7222,(R u65 Z66 65)⟩,⟨Z959,Z4812,Z959,Z959⟩,⟨(R (R u96 (R Z1675 u88 88) 96) u128 128),Z5331,(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (R u96 (R Z1675 u88 88) 96) u128 128)⟩,⟨(R u49 Z2531 49),(R Z6564 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z263,Z3885,(R (R Z7332 u16 16) u88 88),Z263⟩,⟨Z1101,Z4944,Z1101,Z1101⟩,⟨Z1959,Z5502,Z1959,Z1959⟩,⟨(R u120 Z2764 120),Z6830,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z390,Z4266,(R Z7451 u92 92),Z390⟩,⟨(R Z1198 u88 88),(R Z5066 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2204,Z5797,Z2204,Z2204⟩,⟨Z3047,Z6937,Z3047,Z3047⟩⟩,⟨⟨(R u45 Z625 45),Z4672,(R (R Z7633 u88 88) u92 92),(R u45 Z625 45)⟩,⟨Z1429,(R Z5186 u78 78),Z1429,Z1429⟩,⟨(R u109 Z2324 109),(R Z6236 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3434,(R Z7041 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R Z7242 u104 104),(R u65 Z127 65)⟩,⟨Z991,Z4840,Z991,Z991⟩,⟨Z1775,Z5385,Z1775,Z1775⟩,⟨(R u113 Z2603 113),Z6728,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4054,(R Z7368 u16 16),(R Z298 u78 78)⟩,⟨Z1127,Z4967,Z1127,Z1127⟩,⟨(R Z1991 u104 104),Z5566,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u120 Z2820 120),Z6852,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z475,Z4351,(R Z7507 u88 88),Z475⟩,⟨(R Z1279 u29 29),(R (R Z5089 u78 78) u90 90),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2233 107),Z5836,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z6961 u92 92),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z747 u16 16),Z4739,(R Z7656 u88 88),(R Z747 u16 16)⟩,⟨(R u93 Z1501 93),Z5217,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2356 109),Z6314,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3489,Z7086,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,Z7150,(R u65 Z21 65)⟩,⟨(R u96 Z822 96),Z4768,Z7723,(R u96 Z822 96)⟩,⟨Z1589,Z5255,Z1589,Z1589⟩,⟨(R u49 Z2490 49),(R Z6412 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z184,Z3794,(R Z7293 u16 16),Z184⟩,⟨Z1018,(R Z4904 u78 78),Z1018,Z1018⟩,⟨Z1858,Z5426,Z1858,Z1858⟩,⟨(R u120 Z2665 120),(R Z6781 u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z344,(R (R Z4139 u78 78) u90 90),Z7414,Z344⟩,⟨Z1154,Z5021,Z1154,Z1154⟩,⟨Z2051,(R Z5635 u90 90),Z2051,Z2051⟩,⟨(R u113 Z2934 113),(R Z6905 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4458 u90 90),(R Z7569 u88 88),(R u107 Z556 107)⟩,⟨Z1324,(R (R Z5120 u78 78) u90 90),Z1324,Z1324⟩,⟨(R u107 Z2269 107),Z5996,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3261 u128 128),Z6983,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3602,(R Z7196 u104 104),(R u1 Z38 1)⟩,⟨Z907,Z4792,Z7778,Z907⟩,⟨(R u93 Z1609 93),Z5302,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u113 Z2519 113),(R Z6464 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R Z7316 u16 16),(R u65 Z225 65)⟩,⟨(R u93 Z1076 93),(R Z4924 u90 90),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1892 45),Z5480,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),Z6807,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z365,Z4224,Z7436,Z365⟩,⟨Z1186,Z5044,Z1186,Z1186⟩,⟨Z2175,Z5692,Z2175,Z2175⟩,⟨Z2999,(R Z6924 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z602,Z4604,Z7597,Z602⟩,⟨(R Z1407 u92 92),(R Z5166 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2311 45),Z6094,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3359,Z7004,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,(R Z7227 u88 88),(R u65 Z70 65)⟩,⟨Z970,Z4820,Z970,Z970⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5339,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),Z6714,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z272,Z3986,(R (R Z7336 u16 16) u88 88),Z272⟩,⟨Z1105,Z4951,Z1105,Z1105⟩,⟨Z1966,(R Z5513 u90 90),Z1966,Z1966⟩,⟨(R u120 Z2776 120),Z6835,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4294,Z7457,(R (R Z404 u88 88) u104 104)⟩,⟨Z1207,(R Z5072 u78 78),Z1207,Z1207⟩,⟨(R u43 Z2213 43),Z5806,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u64 Z3065 64),Z6941,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4684,(R Z7639 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1436 u32 32),Z5196,(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u109 Z2328 109),(R Z6252 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R Z7055 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3715,(R Z7249 u92 92),Z158⟩,⟨Z995,Z4846,Z995,Z995⟩,⟨Z1781,Z5394,Z1781,Z1781⟩,⟨(R u113 Z2613 113),(R Z6742 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z308,Z4068,(R Z7381 u16 16),Z308⟩,⟨Z1131,Z4973,Z1131,Z1131⟩,⟨(R Z1995 u104 104),Z5576,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2828,(R Z6863 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4366,(R Z7523 u92 92),(R (R Z506 u78 78) u90 90)⟩,⟨Z1308,(R Z5096 u78 78),Z1308,Z1308⟩,⟨(R u107 Z2237 107),Z5851,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6965 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z758,Z4746,(R Z7665 u88 88),Z758⟩,⟨(R u93 Z1509 93),Z5227,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6334,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3496,(R Z7101 u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R (R Z7176 u16 16) u88 88),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4772,(R (R Z7735 u92 92) u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1594 u29 29) u32 32),Z5280,(R (R Z1594 u29 29) u32 32),(R (R Z1594 u29 29) u32 32)⟩,⟨(R u113 Z2506 113),Z6422,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z188,Z3810,(R (R Z7297 u16 16) u92 92),Z188⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4908 u78 78) u90 90),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1866,(R Z5435 u90 90),Z1866,Z1866⟩,⟨(R u120 Z2671 120),(R Z6787 u104 104),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z348,(R Z4156 u78 78),Z7419,Z348⟩,⟨Z1158,Z5026,Z1158,Z1158⟩,⟨Z2058,(R Z5642 u90 90),Z2058,Z2058⟩,⟨(R u62 Z2958 62),Z6909,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z565,Z4484,(R Z7573 u88 88),Z565⟩,⟨Z1330,(R Z5129 u78 78),Z1330,Z1330⟩,⟨(R u107 Z2273 107),Z6012,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u64 Z3270 64),Z6988,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3612,(R Z7205 u92 92),(R u1 Z42 1)⟩,⟨(R Z931 u90 90),Z4798,(R Z7785 u104 104),(R Z931 u90 90)⟩,⟨(R u93 Z1613 93),Z5313,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u49 Z2523 49),Z6520,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,(R Z7323 u16 16),(R u65 Z232 65)⟩,⟨(R u93 Z1088 93),Z4931,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1930 109),Z5487,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),(R Z6818 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4236,Z7441,(R Z374 u16 16)⟩,⟨Z1190,Z5055,Z1190,Z1190⟩,⟨Z2180,Z5699,Z2180,Z2180⟩,⟨(R u107 Z3031 107),(R Z6928 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z612 u92 92),Z4624,Z7601,(R Z612 u92 92)⟩,⟨(R Z1411 u92 92),(R Z5172 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2315 109),(R Z6124 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3388,(R Z7010 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R Z7231 u88 88),(R u1 Z91 1)⟩,⟨Z982,(R Z4826 u90 90),Z982,Z982⟩,⟨Z1742,(R Z5349 u90 90),Z1742,Z1742⟩,⟨(R u113 Z2555 113),Z6718,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z285,Z4016,(R (R Z7340 u16 16) u88 88),Z285⟩,⟨Z1109,Z4957,Z1109,Z1109⟩,⟨Z1975,(R Z5518 u90 90),Z1975,Z1975⟩,⟨(R Z2809 u56 56),(R (R Z6842 u92 92) u104 104),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4310,(R Z7477 u104 104),(R u65 Z437 65)⟩,⟨(R Z1224 u56 56),(R Z5076 u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u43 Z2224 43),Z5818,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3080,Z6946,Z3080,Z3080⟩⟩,⟨⟨(R Z692 u16 16),Z4726,(R (R (R Z7646 u88 88) u92 92) u104 104),(R Z692 u16 16)⟩,⟨(R u93 Z1493 93),Z5203,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6298,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3458,(R Z7065 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z162,Z3724,(R Z7254 u92 92),Z162⟩,⟨Z999,Z4873,Z999,Z999⟩,⟨(R u107 Z1815 107),Z5402,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,(R Z6752 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z323,Z4096,Z7398,Z323⟩,⟨Z1141,(R Z4982 u90 90),Z1141,Z1141⟩,⟨Z2018,(R Z5590 u90 90),Z2018,Z2018⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z6872 u104 104),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4376,(R Z7529 u92 92),(R (R Z511 u78 78) u90 90)⟩,⟨Z1312,(R (R Z5102 u78 78) u90 90),Z1312,Z1312⟩,⟨(R u107 Z2241 107),Z5867,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z6969,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z773,(R Z4752 u78 78),(R Z7685 u88 88),Z773⟩,⟨(R u93 Z1515 93),Z5234,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6350,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3503,Z7119,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,(R Z7186 u16 16),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4779,(R Z7739 u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 (R u93 Z1601 93) 96),Z5286,(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨(R u113 Z2510 113),Z6436,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z192,Z3823,(R Z7302 u16 16),Z192⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4914 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1883,(R Z5442 u90 90),Z1883,Z1883⟩,⟨Z2678,(R Z6794 u88 88),Z2678,Z2678⟩⟩,⟨⟨Z352,(R Z4168 u78 78),(R Z7425 u88 88),Z352⟩,⟨Z1162,Z5031,Z1162,Z1162⟩,⟨Z2067,Z5672,Z2067,Z2067⟩,⟨Z2975,Z6914,Z2975,Z2975⟩⟩,⟨⟨(R Z587 u16 16),Z4502,Z7579,(R Z587 u16 16)⟩,⟨Z1361,(R Z5135 u78 78),Z1361,Z1361⟩,⟨(R u107 Z2277 107),Z6044,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3322,(R Z6994 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R Z7217 u92 92),(R u65 Z62 65)⟩,⟨Z936,Z4805,Z936,Z936⟩,⟨(R u96 Z1654 96),Z5322,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2527 49),(R Z6540 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,Z3881,(R Z7327 u16 16),Z247⟩,⟨Z1097,Z4937,Z1097,Z1097⟩,⟨Z1943,Z5494,Z1943,Z1943⟩,⟨(R u62 Z2751 62),(R Z6822 u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z379 u16 16),Z4256,(R (R Z7447 u92 92) u104 104),(R Z379 u16 16)⟩,⟨Z1194,(R (R Z5060 u78 78) u90 90),Z1194,Z1194⟩,⟨Z2200,Z5791,Z2200,Z2200⟩,⟨(R u107 Z3041 107),Z6933,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z616 u92 92),Z4648,Z7610,(R Z616 u92 92)⟩,⟨Z1421,(R Z5178 u78 78),Z1421,Z1421⟩,⟨(R u109 Z2320 109),Z6182,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3397,Z7029,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,(R Z7236 u88 88),(R u65 Z117 65)⟩,⟨Z986,(R Z4832 u90 90),Z986,Z986⟩,⟨Z1768,Z5358,Z1768,Z1768⟩,⟨(R u49 Z2576 49),Z6722,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4040,(R (R Z7358 u16 16) u92 92),(R Z294 u78 78)⟩,⟨Z1113,Z4961,Z1113,Z1113⟩,⟨Z1987,Z5560,Z1987,Z1987⟩,⟨(R u120 Z2816 120),Z6848,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z463,Z4338,Z7492,Z463⟩,⟨Z1254,(R Z5083 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2228 107),Z5825,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6950,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z696,Z4735,(R Z7652 u88 88),Z696⟩,⟨(R u93 Z1497 93),Z5210,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),Z6306,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3464,(R Z7072 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z166,Z3756,Z7263,Z166⟩,⟨Z1003,Z4882,Z1003,Z1003⟩,⟨(R u107 Z1828 107),Z5409,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2651 u56 56),Z6760,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z331,Z4118,Z7402,Z331⟩,⟨(R Z1145 u88 88),(R Z4986 u90 90),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2038,(R Z5620 u90 90),Z2038,Z2038⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),Z6892,(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u43 Z522 43),Z4412,Z7534,(R u43 Z522 43)⟩,⟨Z1316,(R Z5108 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2245 43),Z5964,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u62 Z3183 62),(R Z6974 u88 88),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z808,(R Z4756 u78 78),(R Z7693 u92 92),Z808⟩,⟨Z1519,(R Z5240 u90 90),Z1519,Z1519⟩,⟨Z2435,Z6365,Z2435,Z2435⟩,⟨Z3517,(R Z7129 u92 92),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3540,Z7142,(R u1 Z18 1)⟩,⟨(R u96 Z813 96),(R Z4763 u78 78),Z7713,(R u96 Z813 96)⟩,⟨(R (R Z1540 u29 29) u32 32),Z5249,(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,⟨(R Z2484 u128 128),(R Z6404 u88 88),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z176,Z3763,Z7283,Z176⟩,⟨Z1008,Z4895,Z1008,Z1008⟩,⟨Z1850,Z5423,Z1850,Z1850⟩,⟨(R u120 Z2660 120),(R Z6775 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z336,(R Z4132 u78 78),(R Z7411 u88 88),Z336⟩,⟨Z1151,Z4996,Z1151,Z1151⟩,⟨(R Z2047 u104 104),(R Z5629 u90 90),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u113 Z2924 113),Z6902,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4448 u90 90),(R Z7554 u104 104),(R u107 Z548 107)⟩,⟨Z1321,(R (R Z5115 u78 78) u90 90),Z1321,Z1321⟩,⟨(R u43 Z2250 43),(R Z5989 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3255,(R Z6979 u88 88),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z35,Z3585,(R Z7192 u92 92),Z35⟩,⟨Z904,(R Z4786 u90 90),Z7773,Z904⟩,⟨(R u96 Z1606 96),Z5295,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2516 113),(R (R Z6456 u88 88) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3861,(R (R Z7310 u16 16) u92 92),(R u1 Z201 1)⟩,⟨(R Z1067 u29 29),Z4921,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z1888 u104 104),Z5475,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2708 113),(R Z6800 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z359,(R Z4188 u78 78),(R Z7432 u88 88),Z359⟩,⟨Z1172,Z5039,Z1172,Z1172⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5686,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2996 u90 90),(R Z6921 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z592,Z4596,(R Z7588 u92 92),Z592⟩,⟨Z1383,(R Z5162 u78 78),Z1383,Z1383⟩,⟨(R u45 Z2306 45),Z6066,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3352,(R Z6999 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,Z7223,(R u65 Z67 65)⟩,⟨Z960,(R Z4813 u90 90),Z960,Z960⟩,⟨(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),Z5334,(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128)⟩,⟨(R u49 Z2532 49),(R Z6578 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z267,Z3886,(R (R (R Z7333 u16 16) u88 88) u92 92),Z267⟩,⟨Z1102,Z4946,Z1102,Z1102⟩,⟨Z1962,Z5507,Z1962,Z1962⟩,⟨Z2770,Z6832,Z2770,Z2770⟩⟩,⟨⟨(R Z400 u88 88),Z4278,Z7454,(R Z400 u88 88)⟩,⟨(R Z1199 u88 88),(R Z5067 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2205,Z5801,Z2205,Z2205⟩,⟨Z3052,Z6938,Z3052,Z3052⟩⟩,⟨⟨(R u45 Z627 45),Z4674,(R Z7634 u88 88),(R u45 Z627 45)⟩,⟨Z1433,(R Z5191 u78 78),Z1433,Z1433⟩,⟨(R u109 Z2325 109),(R Z6242 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3437,Z7044,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,Z7244,(R u65 Z128 65)⟩,⟨Z992,Z4841,Z992,Z992⟩,⟨Z1778,Z5389,Z1778,Z1778⟩,⟨(R u113 Z2604 113),Z6733,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4056,(R (R Z7371 u16 16) u104 104),(R Z299 u78 78)⟩,⟨Z1128,Z4970,Z1128,Z1128⟩,⟨(R Z1992 u104 104),Z5569,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u120 Z2821 120),Z6853,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z478,Z4352,(R Z7508 u88 88),Z478⟩,⟨(R u93 Z1292 93),(R Z5090 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2234 107),Z5838,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3143 109),Z6962,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4742,(R Z7657 u88 88),(R Z748 u16 16)⟩,⟨(R u93 Z1503 93),Z5219,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2357 109),Z6316,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3491,Z7087,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R Z7173 u16 16),(R u65 Z22 65)⟩,⟨(R u96 Z823 96),Z4769,Z7727,(R u96 Z823 96)⟩,⟨Z1590,Z5257,Z1590,Z1590⟩,⟨(R u49 Z2491 49),Z6414,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z185,Z3795,(R Z7294 u16 16),Z185⟩,⟨Z1019,(R Z4905 u78 78),Z1019,Z1019⟩,⟨Z1859,Z5428,Z1859,Z1859⟩,⟨(R u120 Z2666 120),Z6782,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z345,(R (R Z4140 u78 78) u90 90),Z7415,Z345⟩,⟨Z1155,Z5022,Z1155,Z1155⟩,⟨Z2053,(R Z5637 u90 90),Z2053,Z2053⟩,⟨(R u113 Z2937 113),Z6906,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4460 u90 90),(R Z7570 u88 88),(R u107 Z557 107)⟩,⟨Z1325,(R (R Z5122 u78 78) u90 90),Z1325,Z1325⟩,⟨(R u107 Z2270 107),(R Z6006 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3262 u128 128),Z6984,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3606,Z7198,(R u1 Z39 1)⟩,⟨Z922,Z4793,Z7779,Z922⟩,⟨(R u93 Z1610 93),Z5304,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2520 113),(R Z6476 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R Z7317 u16 16),(R u65 Z226 65)⟩,⟨(R u93 Z1077 93),Z4928,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1918 109),Z5482,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),Z6809,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z366,Z4228,Z7437,Z366⟩,⟨Z1187,Z5046,Z1187,Z1187⟩,⟨Z2176,Z5693,Z2176,Z2176⟩,⟨(R u43 Z3009 43),(R Z6925 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z604,Z4612,Z7598,Z604⟩,⟨(R Z1408 u92 92),(R Z5167 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2312 45),Z6096,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3373,Z7005,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R (R Z7228 u88 88) u92 92),(R u65 Z71 65)⟩,⟨Z971,Z4821,Z971,Z971⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5345 u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6715 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z276,Z3988,(R (R (R Z7337 u16 16) u88 88) u104 104),Z276⟩,⟨Z1106,Z4952,Z1106,Z1106⟩,⟨Z1967,(R Z5514 u90 90),Z1967,Z1967⟩,⟨(R Z2785 u126 126),Z6836,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4296,Z7458,(R (R Z405 u88 88) u104 104)⟩,⟨Z1213,(R Z5073 u78 78),Z1213,Z1213⟩,⟨(R u43 Z2214 43),Z5808,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3067,Z6942,Z3067,Z3067⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4692,(R Z7641 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1437,Z5199,Z1437,Z1437⟩,⟨Z2329,(R (R Z6253 u16 16) u92 92),Z2329,Z2329⟩,⟨Z3454,(R (R Z7056 u16 16) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z159,Z3716,(R Z7250 u92 92),Z159⟩,⟨Z996,Z4848,Z996,Z996⟩,⟨Z1782,Z5396,Z1782,Z1782⟩,⟨(R u113 Z2614 113),(R Z6748 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z309,(R Z4072 u90 90),(R (R Z7383 u16 16) u104 104),Z309⟩,⟨Z1138,Z4976,Z1138,Z1138⟩,⟨Z1996,Z5578,Z1996,Z1996⟩,⟨Z2831,(R Z6869 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R Z507 u78 78),Z4368,(R (R Z7525 u92 92) u104 104),(R Z507 u78 78)⟩,⟨Z1309,(R Z5097 u78 78),Z1309,Z1309⟩,⟨(R u107 Z2238 107),Z5854,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6966,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z764,Z4748,(R Z7669 u88 88),Z764⟩,⟨(R u93 Z1510 93),Z5229,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6336,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3498,(R (R Z7108 u88 88) u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R Z7177 u16 16),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4775,(R Z7736 u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1595 u29 29) u32 32),Z5282,(R (R Z1595 u29 29) u32 32),(R (R Z1595 u29 29) u32 32)⟩,⟨(R u113 Z2507 113),(R Z6426 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z189,Z3811,(R Z7298 u16 16),Z189⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4909 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1873,(R Z5437 u90 90),Z1873,Z1873⟩,⟨(R u120 Z2672 120),Z6788,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z349,(R Z4160 u78 78),Z7421,Z349⟩,⟨Z1159,Z5028,Z1159,Z1159⟩,⟨Z2060,(R Z5644 u90 90),Z2060,Z2060⟩,⟨(R u62 Z2959 62),Z6910,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨Z568,Z4488,(R Z7574 u88 88),Z568⟩,⟨Z1332,(R Z5130 u78 78),Z1332,Z1332⟩,⟨(R u107 Z2274 107),Z6032,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6990,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,Z7206,(R u1 Z43 1)⟩,⟨Z932,(R Z4800 u90 90),Z7788,Z932⟩,⟨(R u93 Z1614 93),Z5315,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2524 49),Z6526,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R Z7324 u16 16),(R u65 Z233 65)⟩,⟨Z1091,Z4932,Z1091,Z1091⟩,⟨(R u109 Z1931 109),Z5489,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R (R Z6819 u88 88) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4244,Z7442,(R Z375 u16 16)⟩,⟨Z1191,(R Z5057 u78 78),Z1191,Z1191⟩,⟨Z2195,Z5701,Z2195,Z2195⟩,⟨(R u107 Z3033 107),(R Z6929 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z613,Z4628,Z7602,Z613⟩,⟨Z1415,(R Z5173 u78 78),Z1415,Z1415⟩,⟨(R u109 Z2316 109),(R Z6132 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3392,Z7012,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3682,(R Z7233 u88 88),(R u1 Z100 1)⟩,⟨Z983,(R Z4829 u90 90),Z983,Z983⟩,⟨Z1754,(R Z5351 u90 90),Z1754,Z1754⟩,⟨(R u113 Z2556 113),(R Z6719 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z286,Z4020,(R (R Z7341 u16 16) u88 88),Z286⟩,⟨Z1110,Z4958,Z1110,Z1110⟩,⟨Z1976,(R Z5520 u90 90),Z1976,Z1976⟩,⟨(R Z2811 u56 56),(R Z6843 u92 92),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4312,Z7481,(R u65 Z440 65)⟩,⟨(R (R Z1225 u32 32) u56 56),(R Z5079 u78 78),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨(R u43 Z2225 43),Z5820,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3092,(R Z6947 u88 88),Z3092,Z3092⟩⟩,⟨⟨(R Z693 u16 16),Z4728,(R (R Z7647 u88 88) u92 92),(R Z693 u16 16)⟩,⟨(R u93 Z1494 93),Z5205,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z6300,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3460,Z7068,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z163,Z3733,(R Z7255 u92 92),Z163⟩,⟨Z1000,Z4875,Z1000,Z1000⟩,⟨(R u107 Z1818 107),Z5403,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,(R Z6754 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z328,Z4100,(R Z7399 u88 88),Z328⟩,⟨(R Z1142 u88 88),(R Z4983 u90 90),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2020,(R Z5593 u90 90),Z2020,Z2020⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6885 u16 16),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z512,Z4388,Z7531,Z512⟩,⟨Z1313,(R Z5103 u78 78),Z1313,Z1313⟩,⟨Z2242,Z5957,Z2242,Z2242⟩,⟨(R u64 (R u62 Z3171 62) 64),(R Z6971 u88 88),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨Z774,(R Z4753 u78 78),(R Z7688 u92 92),Z774⟩,⟨(R u93 Z1516 93),(R Z5235 u90 90),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6354 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3505,Z7123,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3578,Z7188,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4781,(R Z7744 u92 92),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 (R u93 Z1602 93) 96),Z5289,(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨(R u113 Z2511 113),Z6438,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z193,Z3825,(R Z7303 u16 16),Z193⟩,⟨Z1042,(R Z4915 u78 78),Z1042,Z1042⟩,⟨(R Z1884 u104 104),Z5448,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2681,(R Z6796 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z353,(R Z4170 u78 78),(R Z7426 u88 88),Z353⟩,⟨Z1163,Z5033,Z1163,Z1163⟩,⟨(R Z2072 u56 56),Z5674,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2986,Z6915,Z2986,Z2986⟩⟩,⟨⟨(R Z588 u16 16),Z4504,Z7581,(R Z588 u16 16)⟩,⟨Z1362,(R Z5137 u78 78),Z1362,Z1362⟩,⟨(R u107 Z2278 107),Z6050,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3325,(R (R Z6995 u92 92) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,Z7218,(R u65 Z63 65)⟩,⟨Z941,Z4807,Z941,Z941⟩,⟨(R u96 (R (R Z1672 u88 88) u92 92) 96),Z5324,(R u96 (R (R Z1672 u88 88) u92 92) 96),(R u96 (R (R Z1672 u88 88) u92 92) 96)⟩,⟨(R u49 Z2528 49),(R Z6552 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z258,Z3882,(R Z7328 u16 16),Z258⟩,⟨Z1098,Z4938,Z1098,Z1098⟩,⟨Z1950,Z5496,Z1950,Z1950⟩,⟨(R u62 Z2754 62),(R (R Z6823 u88 88) u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z380,Z4258,(R Z7448 u92 92),Z380⟩,⟨(R Z1195 u88 88),(R Z5061 u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2201,Z5793,Z2201,Z2201⟩,⟨(R u107 Z3042 107),(R Z6934 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z617 u92 92),Z4652,Z7623,(R Z617 u92 92)⟩,⟨Z1422,(R Z5180 u78 78),Z1422,Z1422⟩,⟨(R u109 Z2321 109),Z6208,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3399,Z7032,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3690,(R Z7238 u92 92),(R u65 Z118 65)⟩,⟨Z988,(R Z4833 u90 90),Z988,Z988⟩,⟨Z1769,Z5360,Z1769,Z1769⟩,⟨(R u49 Z2579 49),Z6723,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4046,(R (R Z7360 u16 16) u92 92),(R Z295 u78 78)⟩,⟨Z1114,Z4963,Z1114,Z1114⟩,⟨Z1988,Z5561,Z1988,Z1988⟩,⟨(R u120 Z2817 120),Z6849,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z466,Z4340,(R (R Z7502 u88 88) u92 92),Z466⟩,⟨(R Z1275 u29 29),(R Z5085 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2229 107),Z5827,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3102 u92 92),Z6954,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z697 u16 16),Z4736,(R Z7653 u88 88),(R Z697 u16 16)⟩,⟨(R u93 Z1498 93),Z5213,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6308,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3465,Z7073,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z167,Z3758,Z7270,Z167⟩,⟨Z1004,Z4883,Z1004,Z1004⟩,⟨Z1833,Z5411,Z1833,Z1833⟩,⟨Z2652,(R Z6766 u16 16),Z2652,Z2652⟩⟩,⟨⟨Z332,Z4120,(R Z7405 u104 104),Z332⟩,⟨(R Z1147 u88 88),(R Z4988 u90 90),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2041,(R Z5622 u90 90),Z2041,Z2041⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),Z6893,(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4420,Z7535,(R u43 Z531 43)⟩,⟨Z1317,(R Z5109 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2246 43),Z5972,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3211,(R Z6975 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u96 Z809 96),(R Z4759 u78 78),(R Z7695 u92 92),(R u96 Z809 96)⟩,⟨Z1536,(R Z5241 u90 90),Z1536,Z1536⟩,⟨(R Z2457 u16 16),Z6366,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3519,Z7138,Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35501 ok35501)
