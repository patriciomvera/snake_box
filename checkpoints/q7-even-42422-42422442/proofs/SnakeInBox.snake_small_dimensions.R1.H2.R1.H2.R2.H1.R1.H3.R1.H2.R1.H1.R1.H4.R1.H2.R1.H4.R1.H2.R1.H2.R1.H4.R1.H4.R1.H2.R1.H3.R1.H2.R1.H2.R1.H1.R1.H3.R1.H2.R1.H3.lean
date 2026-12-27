import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s29380 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 57349) (lf 57349)) (node (lf 88521357582479) (lf 7822176175558769311768) (lf 88521357582479) (lf 88521357582479)) (node (lf 1116992775226982552) (lf 122606285078542) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 14832795852) (lf 6567788569145960087572) (lf 14832795852) (lf 14832795852))) (node (node (lf 40134926016521) (lf 3162443) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112224777) (lf 810734800788160542) (lf 57727112224777) (lf 57727112224777)) (node (lf 55531042086981) (lf 122606687223846) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266164902) (lf 1098975076840013872) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171471) (lf 89620398735384) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 918828887084367916) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 6051198663690790535176) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906709681) (lf 855787294433984550) (lf 15906709681) (lf 15906709681))) (node (node (lf 810731505810817156) (lf 1144024269602144328) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 102816619602099) (lf 1117005965339246656) (lf 102816619602099) (lf 102816619602099)) (node (lf 1827033) (lf 103364831576076) (lf 1827033) (lf 1827033)) (lf 16846250171))) (node (node (node (lf 1138823) (lf 3162407) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 1143997876692058136) (lf 1351843) (lf 1351843)) (node (lf 105015911211163) (lf 1004399483859370004) (lf 105015911211163) (lf 105015911211163)) (node (lf 942187) (lf 103364025778196) (lf 942187) (lf 942187))) (node (node (lf 92919001391241) (lf 3375457) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342749833) (lf 954849988864278558) (lf 11342749833) (lf 11342749833)) (node (lf 5302181895) (lf 1062965521945559082) (lf 5302181895) (lf 5302181895)) (node (lf 16712016073) (lf 107762877595716) (lf 16712016073) (lf 16712016073))) (node (node (lf 9346855575561) (lf 1144021518340046878) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819243151) (lf 900818886352961588) (lf 12819243151) (lf 12819243151)) (node (lf 61028331806735) (lf 1044923083607834632) (lf 61028331806735) (lf 61028331806735)) (node (lf 2007157) (lf 882808892466692138) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 9371630615761105649680) (lf 10671546503) (lf 10671546503)) (node (lf 1387172460461588500) (lf 927853679867445324) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120901717) (lf 882808890453426188) (lf 8120901717) (lf 8120901717)) (lf 1040449))) (node (node (node (lf 2483134469) (lf 3309873) (lf 2483134469) (lf 2483134469)) (node (lf 125905424130181) (lf 94564442800156) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738356244535) (lf 122607493185586) (lf 35738356244535) (lf 35738356244535)) (node (lf 7852597349) (lf 1062939682751217700) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403029131) (lf 3178861) (lf 10403029131) (lf 10403029131)) (node (lf 129205167038635) (lf 900812289283194920) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485861384) (lf 1099000916437008432) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15772246187) (lf 747687703466000420) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015049) (lf 98966986031156) (lf 97316511015049) (lf 97316511015049)) (node (lf 1071961176731369614) (lf 9150422830154240180278) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 44535523123217) (lf 846770197561163784) (lf 44535523123217) (lf 44535523123217)) (node (lf 1103514964915290292) (lf 1044938479589195826) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10805780629) (lf 7527046280379342618640) (lf 10805780629) (lf 10805780629)) (node (lf 134702859460773) (lf 122606285029384) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007709) (lf 1098966279539032078) (lf 1007709) (lf 1007709)) (lf 3293443))) (node (node (node (lf 1105927) (lf 3326271) (lf 1105927) (lf 1105927)) (node (lf 12282306727) (lf 112156629106716) (lf 12282306727) (lf 12282306727)) (node (lf 17114325179) (lf 1004399484933111844) (lf 17114325179) (lf 17114325179)) (node (lf 16443547845) (lf 103365502828586) (lf 16443547845) (lf 16443547845))) (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511147) (lf 954855486422417448) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893214411) (lf 1062972120760156228) (lf 13893214411) (lf 13893214411)) (node (lf 1648386740300103758) (lf 103365099520036) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 12013756563) (lf 109964249595968) (lf 12013756563) (lf 12013756563)) (node (lf 1450153) (lf 1116994970222854202) (lf 1450153) (lf 1450153)) (node (lf 121510330671253) (lf 855758701360300040) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872496543863466164312) (lf 1062977068025610344) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550660251) (lf 7822320286348798918672) (lf 12550660251) (lf 12550660251)) (node (lf 12282290327) (lf 122606285062156) (lf 12282290327) (lf 12282290327)) (node (lf 1728667) (lf 792721505279934484) (lf 1728667) (lf 1728667)) (lf 3211535)))) (node (node (node (node (lf 90119) (lf 3522845) (lf 90119) (lf 90119)) (node (lf 8191210140627843104910) (lf 774702703086764056) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 34638576115755) (lf 1004399483456716814) (lf 34638576115755) (lf 34638576115755)) (node (lf 1040479) (lf 9002758786880050085908) (lf 1040479) (lf 1040479))) (node (node (lf 79791760605869319544422404) (lf 3359055) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11342766245) (lf 9150404802561591132190) (lf 11342766245) (lf 11342766245)) (node (lf 117111747322053) (lf 950356289807319082) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282196222757368004648) (lf 1071954578587369522) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9731956875) (lf 1144021517937393688) (lf 9731956875) (lf 9731956875)) (node (lf 8707709976289488486564) (lf 1116987273641459756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 846758102933078024) (lf 130306960629957) (lf 130306960629957)) (node (lf 15973843120) (lf 1062952877293404198) (lf 15973843120) (lf 15973843120))) (node (node (lf 954862087049461892) (lf 113262784675918) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 133603213598867) (lf 1144030862041055296) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728711) (lf 1044923083876270092) (lf 1728711) (lf 1728711)) (lf 8523735103))) (node (node (node (lf 1204363) (lf 3309863) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 954846690329395224) (lf 1351717) (lf 1351717)) (node (lf 9224227824150620029082) (lf 122605479264276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 855765298430066708) (lf 1925349) (lf 1925349))) (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637815465) (lf 774711501327269928) (lf 15637815465) (lf 15637815465)) (node (lf 15503843527) (lf 1098994318964588586) (lf 15503843527) (lf 15503843527)) (node (lf 9150634525732254580904) (lf 127554087092304) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 44531361898505) (lf 92369916264488) (lf 44531361898505) (lf 44531361898505)) (node (lf 11476983951) (lf 98962489475124) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465358) (lf 6125057697579801018376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852433461) (lf 1071960076816597034) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 79171279880208) (lf 1253401) (lf 1253401)) (node (lf 16443154611) (lf 1144026463994642508) (lf 16443154611) (lf 16443154611)) (node (lf 6510288921) (lf 1071960074803331084) (lf 6510288921) (lf 6510288921)) (lf 991329))) (node (node (node (lf 4630814725) (lf 3277107) (lf 4630814725) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 100059853537308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823350956087) (lf 122608298491966) (lf 69823350956087) (lf 69823350956087)) (node (lf 7315693637) (lf 792724804620124198) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3162479) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 92365419708456) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 116011631607876) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693645) (lf 846770199440212004) (lf 7315693645) (lf 7315693645))) (node (node (lf 97317584773261) (lf 100066497396790) (lf 97317584773261) (lf 97317584773261)) (node (lf 35737416605737) (lf 954863182198341686) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750395921) (lf 792708306576998408) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523800631) (lf 882809993186279486) (lf 8523800631) (lf 8523800631))) (node (node (lf 119307817394313) (lf 7527082309176361648144) (lf 119307817394313) (lf 119307817394313)) (node (lf 1499191) (lf 1004396184519131144) (lf 1499191) (lf 1499191)) (node (lf 1007643) (lf 8560036925811680657422) (lf 1007643) (lf 1007643)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 15503646887) (lf 139646433230876) (lf 15503646887) (lf 15503646887)) (node (lf 140200551833759) (lf 1004407181514620964) (lf 140200551833759) (lf 140200551833759)) (node (lf 7449944167) (lf 1044928582776586282) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743115) (lf 3391869) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 9372062974519473537064) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 1062977070374420584) (lf 13893197963) (lf 13893197963)) (node (lf 1958123) (lf 1098981674178215972) (lf 1958123) (lf 1958123))) (node (node (lf 46731190542357) (lf 6442975267) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879653521) (lf 1144016568389992506) (lf 11879653521) (lf 11879653521)) (node (lf 9003002018649834406036) (lf 1071931485487497224) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712114409)) (node (node (lf 1279038238836817932) (lf 9371864802941729341456) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12282405017) (lf 1004396184787566604) (lf 12282405017) (lf 12282405017)) (node (lf 9224371956932425629850) (lf 882793497827508244) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408145)))) (node (node (node (node (lf 548875) (lf 3473695) (lf 548875) (lf 548875)) (node (lf 10805821592) (lf 819738699360550936) (lf 10805821592) (lf 10805821592)) (node (lf 105016045559979) (lf 1062972117136277518) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826975) (lf 846773496901402644) (lf 1826975) (lf 1826975))) (node (node (lf 92918464454791) (lf 3424597) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318121824393) (lf 9150422816960100646942) (lf 97318121824393) (lf 97318121824393)) (node (lf 117111747289221) (lf 122608164356138) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016103) (lf 12617777232) (lf 16712016103) (lf 16712016103))) (node (node (lf 10671497359) (lf 10939531292) (lf 10671497359) (lf 10671497359)) (node (lf 8707709976289488437388) (lf 9371873825534146887724) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097464516) (lf 9002677715489687502856) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7852679219) (lf 8781532975879558823974) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 136350381572192) (lf 3691192343) (lf 3691192343)) (node (lf 8929061900174174208146) (lf 7822338331533634011208) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023647) (lf 846766899294666764) (lf 2023647) (lf 2023647)) (lf 140204310388927))) (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 819741997224149020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399665325) (lf 122606553661476) (lf 103916399665325) (lf 103916399665325)) (node (lf 1925351) (lf 765702107344224292) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399556) (lf 3228003) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10994520700901422022666) (lf 810740298346299432) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 48933703852101) (lf 122608164405296) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960491) (lf 1062977066146562152) (lf 7449960491) (lf 7449960491))) (node (node (lf 44533509398541) (lf 107213926957100) (lf 44533509398541) (lf 44533509398541)) (node (lf 16040419471) (lf 7822320306140008218676) (lf 16040419471) (lf 16040419471)) (node (lf 999912930287337614) (lf 7231862342004387381256) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 134706483601589) (lf 855787295105073200) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10330573011789929414664) (lf 756683906530738192) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 134702322573477) (lf 1117009263874277460) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564368585) (lf 738678309348737038) (lf 14564368585) (lf 14564368585)) (lf 3162371))) (node (node (node (lf 13221568645) (lf 3522869) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 109955995140124) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705567) (lf 129756533358700) (lf 69823216705567) (lf 69823216705567)) (node (lf 6778560549) (lf 882796797167697958) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 7600959370658021179432) (lf 24741897609229) (lf 24741897609229)) (node (lf 972888033719779464) (lf 129757338894444) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726061) (lf 7010555471708161441828) (lf 15906726061) (lf 15906726061))) (node (node (lf 792721505079378060) (lf 1144021519950659638) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11215908654132547092496) (lf 954863183003811894) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728707) (lf 9002812823478508863496) (lf 1728707) (lf 1728707)) (node (lf 16712130743) (lf 1098982775300456510) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 900799095143661584) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578646) (lf 1004407179635572744) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810635) (lf 882808890587643918) (lf 1810635) (lf 1810635)) (lf 3326217))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663461) (lf 9371702681051725103134) (lf 26940786663461) (lf 26940786663461)) (node (lf 175926223028272) (lf 1071979317867429924) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040927463) (lf 801737501433020464) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 810742497369554988) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710789) (lf 720652915320127496) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718415) (lf 9003056033251550101540) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840614172431630340) (lf 136350381572160) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 32439150206995) (lf 109957605818432) (lf 32439150206995) (lf 32439150206995)) (node (lf 974937) (lf 6051198665889813790732) (lf 974937) (lf 974937)) (lf 2056315)) (node (node (lf 10478164980977407000588) (lf 1116971880478933008) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16711606425) (lf 122608164110348) (lf 16711606425) (lf 16711606425)) (node (lf 6510321693) (lf 1098966279941685268) (lf 6510321693) (lf 6510321693)) (lf 3293461)))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 900803493190172696) (lf 303139) (lf 303139)) (node (lf 103916399648923) (lf 1004393986301149204) (lf 103916399648923) (lf 103916399648923)) (node (lf 942181) (lf 9002803822876323872788) (lf 942181) (lf 942181))) (node (node (lf 92918464454789) (lf 3359063) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402121) (lf 954849988058808350) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670170696942895236) (lf 116009885892650) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016101) (lf 134153036365940) (lf 16712016101) (lf 16712016101))) (node (node (lf 10671480967) (lf 89620801388574) (lf 10671480967) (lf 10671480967)) (node (lf 16040468651) (lf 819754092523339828) (lf 16040468651) (lf 16040468651)) (node (lf 8707854107422429315212) (lf 792721504474628104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846348531) (lf 9003083055948826001446) (lf 16846348531) (lf 16846348531))) (node (node (lf 10268893319) (lf 139646433230915) (lf 10268893319) (lf 10268893319)) (node (lf 64324987412517) (lf 954873078608461896) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023575) (lf 846770197829599244) (lf 2023575) (lf 2023575)) (lf 1148553160883421374))) (node (node (node (lf 1409359877) (lf 3326251) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 1144001175226662940) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685099180) (lf 122606956314666) (lf 12685099180) (lf 12685099180)) (node (lf 1990851) (lf 855774099891798052) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3211625) (lf 2885804043) (lf 2885804043)) (node (lf 10994736881380117200906) (lf 9371765736944066543656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729796874249) (lf 122607358312496) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 6272640672762163413028) (lf 15906726091) (lf 15906726091))) (node (node (lf 79724190736521) (lf 94568939520044) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040583311) (lf 1144013269855109172) (lf 16040583311) (lf 16040583311)) (node (lf 44535523156041) (lf 6494001586253917896712) (lf 44535523156041) (lf 44535523156041)) (node (lf 134705544077493) (lf 1062952877964492848) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88520954929289) (lf 756683908678221840) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148056213) (lf 1004379691844468744) (lf 12148056213) (lf 12148056213)) (node (lf 14564270233) (lf 103364831592462) (lf 14564270233) (lf 14564270233)) (lf 3227907))) (node (node (node (lf 11074183301) (lf 3391803) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912192706764834) (lf 136347495432220) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12819325111) (lf 134155385176180) (lf 12819325111) (lf 12819325111)) (node (lf 15638241445) (lf 1071947981517602854) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217674763) (lf 3309941) (lf 42334217674763) (lf 42334217674763)) (node (lf 59926672416805) (lf 918826689403387944) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296242312) (lf 1044957721847988286) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1067481769849749676) (lf 846774597486788644) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3422724115) (lf 918841538850160698) (lf 3422724115) (lf 3422724115)) (node (lf 11215908654132547092496) (lf 918836583665762362) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 64327135043605) (lf 1044938476770623496) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783927) (lf 1098986073835339844) (lf 17114783927) (lf 17114783927))) (node (node (lf 3959660571) (lf 79171280175120) (lf 3959660571) (lf 3959660571)) (node (lf 16577388723) (lf 1062972116733624328) (lf 16577388723) (lf 16577388723)) (node (lf 2056415) (lf 1071960074937548814) (lf 2056415) (lf 2056415)) (lf 3260685))) (node (node (node (lf 13356032135) (lf 3375433) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128487) (lf 9371720695450234617886) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630403) (lf 1004399485067329574) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 96767761317936) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046280383705464964) (lf 107212047908880) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 837764092986343468) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162573) (lf 720654014831771656) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718415) (lf 8560081975002093977638) (lf 17114718415) (lf 17114718415))) (node (node (lf 117110136283283) (lf 918844288233209928) (lf 117110136283283) (lf 117110136283283)) (node (lf 92487031319406406334308386) (lf 112156629106752) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 581655) (lf 738678309214519308) (lf 581655) (lf 581655)) (lf 17114816755)) (node (node (lf 10551960982613777399830) (lf 1116976278524887064) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16711491737) (lf 1044957718492545036) (lf 16711491737) (lf 16711491737)) (node (lf 761933) (lf 7231862348601457147924) (lf 761933) (lf 761933)) (lf 3424537))))) (node (node (node (node (node (lf 90117) (lf 3440925) (lf 90117) (lf 90117)) (node (lf 105014166282383) (lf 756688306724732952) (lf 105014166282383) (lf 105014166282383)) (node (lf 136351657033880) (lf 1004392886386851854) (lf 136351657033880) (lf 136351657033880)) (node (lf 1826911) (lf 846767999343181844) (lf 1826911) (lf 1826911))) (node (node (lf 40134926082057) (lf 3375437) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128457) (lf 6863008537417445982238) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681079912863791333380) (lf 1044957720237375526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 103366039699506) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 107212584779800) (lf 43432789811215) (lf 43432789811215)) (node (lf 130303739076749) (lf 927836086473326636) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 6272559592575707807752) (lf 130305886871749) (lf 130305886871749)) (node (lf 15973843176) (lf 882808892198256678) (lf 15973843176) (lf 15973843176))) (node (node (lf 954846693886673028) (lf 927853686511222860) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 102816485367955) (lf 1144027563506122816) (lf 102816485367955) (lf 102816485367955)) (node (lf 1777863) (lf 855771899526365196) (lf 1777863) (lf 1777863)) (lf 958573))) (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 7822320290746845429784) (lf 1368227) (lf 1368227)) (node (lf 138001528610987) (lf 116011094409236) (lf 138001528610987) (lf 138001528610987)) (node (lf 876611) (lf 1044938477575929876) (lf 876611) (lf 876611))) (node (node (lf 110511187435657) (lf 3408225) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637749925) (lf 1116979577060327454) (lf 15637749925) (lf 15637749925)) (node (lf 13893181639) (lf 1062972119015325738) (lf 13893181639) (lf 13893181639)) (node (lf 16712016041) (lf 1062957274937262148) (lf 16712016041) (lf 16712016041))) (node (node (lf 26939175854093) (lf 878304193193394216) (lf 26939175854093) (lf 26939175854093)) (node (lf 16040583345) (lf 918833285130879028) (lf 16040583345) (lf 16040583345)) (node (lf 61028197556239) (lf 1062937482117349384) (lf 61028197556239) (lf 61028197556239)) (node (lf 8121131093) (lf 103365502173226) (lf 8121131093) (lf 8121131093))) (node (node (lf 12282224791) (lf 79169132396560) (lf 12282224791) (lf 12282224791)) (node (lf 12685058227) (lf 9150512914241415659596) (lf 12685058227) (lf 12685058227)) (node (lf 5973385241) (lf 103363488907276) (lf 5973385241) (lf 5973385241)) (lf 8523817057))) (node (node (node (lf 4630618117) (lf 3162419) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 98960341893148) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356244511) (lf 12617777235) (lf 35738356244511) (lf 35738356244511)) (node (lf 7047258181) (lf 1071946882005975076) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3244397) (lf 11476770955) (lf 11476770955)) (node (lf 12550758539) (lf 918826688061112360) (lf 12550758539) (lf 12550758539)) (node (lf 128106595147973) (lf 1004407182454145074) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 8560036937906308562980) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 97317584773263) (lf 107214464090164) (lf 97317584773263) (lf 97317584773263)) (node (lf 1071961176731336846) (lf 9371783759039157452854) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750412305) (lf 765686708812726280) (lf 53331750412305) (lf 53331750412305)) (node (lf 1117027413064843444) (lf 1071960077353467954) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10268876937) (lf 9150359758868735950864) (lf 10268876937) (lf 10268876937)) (node (lf 134702859460757) (lf 1004392885984198664) (lf 134702859460757) (lf 134702859460757)) (node (lf 761883) (lf 6125057700878335901710) (lf 761883) (lf 761883)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 11342766215) (lf 113256140750876) (lf 11342766215) (lf 11342766215)) (node (lf 140200551866527) (lf 1004400584444756004) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443547813) (lf 855777398426681386) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 9371900844932887904296) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 127558314950736) (lf 15772262603) (lf 15772262603)) (node (lf 1648386740300070990) (lf 1044938478649671716) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 7748434236364146507923) (lf 112163272884288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450129) (lf 1144016568389730362) (lf 1450129) (lf 1450129)) (node (lf 134704470204565) (lf 882780299124572168) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554793) (lf 1071984267280367720) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627475) (lf 900799096754339856) (lf 12550627475) (lf 12550627475)) (node (lf 16577388711) (lf 1004392886252634124) (lf 16577388711) (lf 16577388711)) (node (lf 2056395) (lf 801728704534691860) (lf 2056395) (lf 2056395)) (lf 3293455)))) (node (node (node (node (lf 155655) (lf 3359007) (lf 155655) (lf 155655)) (node (lf 8191210140627843072142) (lf 810731500105793560) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11585104751532957909018) (lf 1004400582968360974) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778271) (lf 846770198366470164) (lf 778271) (lf 778271))) (node (node (lf 79791760605869320014209030) (lf 3457359) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 92919941079177) (lf 9371765731446508404766) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377215173) (lf 1004399485335765034) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282128667113555558440) (lf 1098976176351641650) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113809185431691) (lf 107214866432028) (lf 113809185431691) (lf 113809185431691)) (node (lf 8707655931444491223180) (lf 1144008871808335916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 7231790284410349322248) (lf 121509793800333) (lf 121509793800333)) (node (lf 15973810352) (lf 1071960076548161574) (lf 15973810352) (lf 15973810352))) (node (node (lf 954862087250813060) (lf 116559172075604) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 6863008549520194945170) (lf 136347495694400) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2023635) (lf 1062937482385784844) (lf 2023635) (lf 2023635)) (lf 115457101795695841518534718))) (node (node (node (lf 1335435) (lf 3326247) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 9150539907251877609496) (lf 29140078370853) (lf 29140078370853)) (node (lf 9224227824150619963546) (lf 1044957719029415956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 882786896194338836) (lf 1990885) (lf 1990885))) (node (node (lf 7379454313395251101828) (lf 3539297) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15637749897) (lf 810740296198815784) (lf 15637749897) (lf 15637749897)) (node (lf 13893165191) (lf 1099000916034355242) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 129753110380624) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398543) (lf 107213658783784) (lf 44533509398543) (lf 44533509398543)) (node (lf 16040419495) (lf 1116991671687970868) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644900102929432590) (lf 6493992579054663139336) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434528969722038816768052) (lf 846774598292095024) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1261021641035644936) (lf 6346391609265000529936) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 103915996995749) (lf 1117005965339394126) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120901705) (lf 1098981672567603212) (lf 8120901705) (lf 8120901705)) (lf 991297))) (node (node (node (lf 9463472261) (lf 3309875) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 100062001020956) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 69823350956063) (lf 14161281104) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315693605) (lf 801732003874881574) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476885643) (lf 3211631) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131685) (lf 1116985074618204200) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 122608701374532) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315497005) (lf 765702101975515172) (lf 7315497005) (lf 7315497005))) (node (node (lf 97317584773257) (lf 107214598045750) (lf 97317584773257) (lf 97317584773257)) (node (lf 26941055115281) (lf 100062001102902) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750363153) (lf 8560081958509419560968) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130803) (lf 104466221760574) (lf 16712130803) (lf 16712130803))) (node (node (lf 14563942553) (lf 810727104206766096) (lf 14563942553) (lf 14563942553)) (node (lf 34638307680295) (lf 1004399483054063624) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608356753915930) (lf 8781397854696597929998) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178761))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 15503515783) (lf 6862945487022662680606) (lf 15503515783) (lf 15503515783)) (node (lf 17114325151) (lf 122606553006116) (lf 17114325151) (lf 17114325151)) (node (lf 7047274535) (lf 1062942981286101034) (lf 7047274535) (lf 7047274535))) (node (node (lf 112709673787531) (lf 3416479) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125925) (lf 6862999537914772619308) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 1099005867393450088) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114718439) (lf 855774094523088932) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801155093) (lf 10939531328) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 918844280247222336) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 1098953083654373384) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712114393)) (node (node (lf 10478164980977407000588) (lf 927820694518611984) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16711606453) (lf 1004399483322499084) (lf 16711606453) (lf 16711606453)) (node (lf 6510321749) (lf 87970862989332) (lf 6510321749) (lf 6510321749)) (lf 3440913)))) (node (node (node (node (lf 548883) (lf 3490079) (lf 548883) (lf 548883)) (node (lf 10805821584) (lf 819738701508034584) (lf 10805821584) (lf 10805821584)) (node (lf 105016045559963) (lf 116009215361044) (lf 105016045559963) (lf 105016045559963)) (node (lf 12986944728738600517712) (lf 7231916391796985692180) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110510650499207) (lf 3473749) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104984289447) (lf 9371783745845017919518) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670172896167502018) (lf 1004407181917274154) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257865) (lf 127555966599272) (lf 15638257865) (lf 15638257865))) (node (node (lf 113810124972175) (lf 13087014940) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879669927) (lf 1116987273641721900) (lf 11879669927) (lf 11879669927)) (node (lf 990904631520952460) (lf 738678308946083848) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577896691) (lf 1044926379995037734) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691241495) (lf 136352529055840) (lf 3691241495) (lf 3691241495)) (node (lf 8929061901273685835922) (lf 918844281589432392) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1826967) (lf 7231862344203410636812) (lf 1826967) (lf 1826967)) (lf 1148555360443678942))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044227608610) (lf 86865713807388) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 103916332548268) (lf 116009618112550) (lf 103916332548268) (lf 103916332548268)) (node (lf 1990887) (lf 792723705108496420) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 3309923) (lf 1138699) (lf 1138699)) (node (lf 10994736881380184383522) (lf 9371756729744811786280) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 57729796874309) (lf 1004407182319927344) (lf 57729796874309) (lf 57729796874309)) (node (lf 7181262891) (lf 1071986464424575084) (lf 7181262891) (lf 7181262891))) (node (node (lf 44533509398537) (lf 918828887084204067) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819161231) (lf 7822338320538517733428) (lf 12819161231) (lf 12819161231)) (node (lf 1071978770998050958) (lf 738665111048454152) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641205973) (lf 882808892869345328) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1261056275853262856) (lf 7527028265980833103888) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12685058213) (lf 1144030862041153620) (lf 12685058213) (lf 12685058213)) (node (lf 16711885013) (lf 765699907113009166) (lf 16711885013) (lf 16711885013)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 3359031) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 112155286831132) (lf 1368103) (lf 1368103)) (node (lf 69823216672799) (lf 129757338665068) (lf 69823216672799) (lf 69823216672799)) (node (lf 15906709733) (lf 91270203179046) (lf 15906709733) (lf 15906709733))) (node (node (lf 42332338626571) (lf 3482023) (lf 42332338626571) (lf 42332338626571)) (node (lf 59926403964965) (lf 7822320299542938452008) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044945627757707400) (lf 130856850522222) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676941) (lf 792723699739787300) (lf 15906676941) (lf 15906676941))) (node (node (lf 792721505079378056) (lf 102265520652346) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1369129474381414440) (lf 1116992771199860790) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1990867) (lf 855787292420718600) (lf 1990867) (lf 1990867)) (node (lf 17114783987) (lf 107764756643908) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080612379) (lf 918813493921579024) (lf 2080612379) (lf 2080612379)) (node (lf 11437512784544503480342) (lf 116007604191240) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056413) (lf 103363623125006) (lf 2056413) (lf 2056413)) (lf 3178765))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 6862963501421172195358) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 1099000915631702052) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 103365905481776) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511141) (lf 9371756731943835041836) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162629) (lf 846753704886501384) (lf 59928820162629) (lf 59928820162629)) (node (lf 2089199) (lf 846770199574429734) (lf 2089199) (lf 2089199))) (node (node (lf 83418980840616371454885892) (lf 136352529055808) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 32439284424723) (lf 1117002666804314176) (lf 32439284424723) (lf 32439284424723)) (node (lf 729111) (lf 846758103201513484) (lf 729111) (lf 729111)) (lf 1040507)) (node (node (lf 1279072873654419468) (lf 1143993478645809168) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12148088985) (lf 950363984375562252) (lf 12148088985) (lf 12148088985)) (node (lf 6241820749) (lf 6125057704176870785044) (lf 6241820749) (lf 6241820749)) (lf 3326229)))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 954846689523925016) (lf 319523) (lf 319523)) (node (lf 138001394393267) (lf 950352989795991572) (lf 138001394393267) (lf 138001394393267)) (node (lf 827459) (lf 846774596413046804) (lf 827459) (lf 827459))) (node (node (lf 110510650499205) (lf 3359067) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879653541) (lf 86867861569566) (lf 11879653541) (lf 11879653541)) (node (lf 8412670172895966150788) (lf 122606955659306) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241481) (lf 882809991307231294) (lf 15638241481) (lf 15638241481))) (node (node (lf 13892837519) (lf 107212987432990) (lf 13892837519) (lf 13892837519)) (node (lf 12819243175) (lf 819754094670823476) (lf 12819243175) (lf 12819243175)) (node (lf 1062970472097415308) (lf 801728703729385480) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577880243) (lf 846773498377797674) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282175639) (lf 139651063988320) (lf 12282175639) (lf 12282175639)) (node (lf 64324987412501) (lf 9371900862525073948744) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002143725928598) (lf 846773496364531724) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9408965512754617893054))) (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 92363272028188) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916332548268) (lf 116010289201200) (lf 103916332548268) (lf 103916332548268)) (node (lf 8929278100447367282850) (lf 882795697656070180) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885902347) (lf 3228009) (lf 2885902347) (lf 2885902347)) (node (lf 12550774955) (lf 837761893963087912) (lf 12550774955) (lf 12550774955)) (node (lf 99135754527527676485877828) (lf 1044957720908464176) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726059) (lf 6494001601647080685604) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520417992845) (lf 107213927219244) (lf 88520417992845) (lf 88520417992845)) (node (lf 855780697633505422) (lf 9372062981116543303732) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750412365) (lf 846767998537875464) (lf 53331750412365) (lf 53331750412365)) (node (lf 1117027414004498612) (lf 1071960077219250224) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10805780631) (lf 9371702673355143708688) (lf 10805780631) (lf 10805780631)) (node (lf 16443154597) (lf 1004380791356112904) (lf 16443154597) (lf 16443154597)) (node (lf 16711884953) (lf 855771899660582926) (lf 16711884953) (lf 16711884953)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 3440955) (lf 13221666949) (lf 13221666949)) (node (lf 10847144904496058220550) (lf 139646432968732) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 105015911309471) (lf 1004393987374891044) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443613413) (lf 1098969579281874982) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957921293) (lf 3342709) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416781) (lf 9371864816135868874792) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 1062972120357503038) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 8560090981101837107236) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 954870335869190202) (lf 10403094675) (lf 10403094675)) (node (lf 11879686313) (lf 927843783054721082) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632900) (lf 1062952875280138248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372063017957968363702) (lf 127555966140496) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3959676955) (lf 1116971880478670864) (lf 3959676955) (lf 3959676955)) (node (lf 12819292327) (lf 1099000913752653832) (lf 12819292327) (lf 12819292327)) (node (lf 1826971) (lf 738678309751390228) (lf 1826971) (lf 1826971)) (lf 3293453))) (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 6715425577628246376478) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 1004400584578973734) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1044931881311469616) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891648401546) (lf 89619862126608) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130304812916909) (lf 837764095133827116) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551661581) (lf 846754804398145544) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960233) (lf 846774597621006374) (lf 16040960233) (lf 16040960233))) (node (node (lf 117108257235077) (lf 927851487487967304) (lf 117108257235077) (lf 117108257235077)) (node (lf 92487031301390908245950482) (lf 1117004865827602496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 974871) (lf 747685508469276684) (lf 974871) (lf 974871)) (lf 17114816747)) (node (node (lf 10551960982613777399822) (lf 711652308303462424) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100067639099544) (lf 1062972117002059788) (lf 100067639099544) (lf 100067639099544)) (node (lf 6241755165) (lf 738671708118220820) (lf 6241755165) (lf 6241755165)) (lf 3473689))))) (node (node (node (node (node (lf 155653) (lf 3473693) (lf 155653) (lf 155653)) (node (lf 8191075032088930599054) (lf 9371702677753190219800) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 136351522816152) (lf 950352989393338382) (lf 136351522816152) (lf 136351522816152)) (node (lf 794719) (lf 7231871355800711905300) (lf 794719) (lf 794719))) (node (node (lf 79790579942186610048679940) (lf 3391821) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920940892388331929608) (lf 819741997895434270) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 97926681115941660810297348) (lf 1062972118746890278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 1044932980823097394) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9961376916589078724614) (lf 89620398997528) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130304812884109) (lf 954857684640202796) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 6493920521460625080328) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857723297968) (lf 103365233737766) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 954862087250813074) (lf 112163273048140) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 133603213615283) (lf 116554675683392) (lf 133603213615283) (lf 133603213615283)) (node (lf 2023641) (lf 882793497290637324) (lf 2023641) (lf 2023641)) (lf 1711434936395595868))) (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 900803494800850968) (lf 1400995) (lf 1400995)) (node (lf 7010609527555859234970) (lf 122608164175892) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 1071960075340202004) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261177481) (lf 3440993) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447385737) (lf 1144001175227203614) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503794375) (lf 1071972721200316458) (lf 15503794375) (lf 15503794375)) (node (lf 15638012073) (lf 1071964474192019524) (lf 15638012073) (lf 15638012073))) (node (node (lf 44531361898509) (lf 92369916002344) (lf 44531361898509) (lf 44531361898509)) (node (lf 16040468623) (lf 927840484519837748) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644900102929465414) (lf 1071944681372106760) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121131061) (lf 1044938479052324906) (lf 8121131061) (lf 8121131061))) (node (node (lf 12282159239) (lf 918813493921284112) (lf 12282159239) (lf 12282159239)) (node (lf 12148170917) (lf 954875277631717452) (lf 12148170917) (lf 12148170917)) (node (lf 6510288969) (lf 1044938477039058956) (lf 6510288969) (lf 6510288969)) (lf 8523817025))) (node (node (node (lf 2483200005) (lf 3195187) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 98962489376796) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956091) (lf 12617777247) (lf 69823350956091) (lf 69823350956091)) (node (lf 7047258149) (lf 1098968479770247204) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3309933) (lf 13624254603) (lf 13624254603)) (node (lf 15772115115) (lf 927833887450071080) (lf 15772115115) (lf 15772115115)) (node (lf 110514274869385) (lf 1062972119552196658) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 8781397866791225835556) (lf 1941613) (lf 1941613))) (node (node (lf 88520417976457) (lf 1144021519816441908) (lf 88520417976457) (lf 88520417976457)) (node (lf 1071961176328683662) (lf 900819985864589366) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750395977) (lf 846773496096096264) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 1098981675117740082) (lf 2023543) (lf 2023543))) (node (node (lf 14563877013) (lf 9371720687753653223440) (lf 14563877013) (lf 14563877013)) (node (lf 134702322458773) (lf 1004393985495842824) (lf 134702322458773) (lf 134702322458773)) (node (lf 679963) (lf 846766899428884494) (lf 679963) (lf 679963)) (lf 3326211))) (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (node (lf 15503532199) (lf 116554675683356) (lf 15503532199) (lf 15503532199)) (node (lf 12819292319) (lf 116011094540324) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 882798996190953514) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017453136196747268) (lf 3219847) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304007577771) (lf 1116985074618466344) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 130856849883216) (lf 13758980235) (lf 13758980235)) (node (lf 17114718443) (lf 1062952877159186468) (lf 17114718443) (lf 17114718443))) (node (node (lf 1220629) (lf 113262784528448) (lf 1220629) (lf 1220629)) (node (lf 11879686313) (lf 954865382027067450) (lf 11879686313) (lf 11879686313)) (node (lf 9003002018649834406084) (lf 1044909887320621064) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130805) (lf 1098982770468323390) (lf 16712130805) (lf 16712130805))) (node (node (lf 12550627467) (lf 9371846788543219826704) (lf 12550627467) (lf 12550627467)) (node (lf 9076653868811560468630) (lf 1004393985764278284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1663131) (lf 103364831641620) (lf 1663131) (lf 1663131)) (lf 3326223)))) (node (node (node (node (lf 548871) (lf 3408159) (lf 548871) (lf 548871)) (node (lf 8191210140077751713934) (lf 810731502253277208) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11585104751532957843482) (lf 122608164126734) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827023) (lf 765693305882492948) (lf 1827023) (lf 1827023))) (node (node (lf 79791760605869320014209028) (lf 3375445) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128104447402149) (lf 837756396404949022) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111478853765) (lf 950357389318963242) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196222757367775272) (lf 104466222415934) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9731956871) (lf 10939269148) (lf 9731956871) (lf 9731956871)) (node (lf 8707709976289488486540) (lf 7527172396562072010796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 666607517010395144) (lf 130305886822541) (lf 130305886822541)) (node (lf 15839592624) (lf 1098981674312433702) (lf 15839592624) (lf 15839592624))) (node (node (lf 1237015) (lf 116561319559252) (lf 1237015) (lf 1237015)) (node (lf 8929061901273753084066) (lf 139646433230912) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728663) (lf 1071944681640542220) (lf 1728663) (lf 1728663)) (lf 140204578889919))) (node (node (node (lf 1597579) (lf 3457321) (lf 1597579) (lf 1597579)) (node (lf 55528894308389) (lf 1116976278525444120) (lf 55528894308389) (lf 55528894308389)) (node (lf 9224218816401005428890) (lf 1062972117538930708) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876163) (lf 1044916484390387732) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793297612932) (lf 3162467) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560081976655523119240) (lf 7527082322370501181480) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8486430125394151096454) (lf 1004400585250062384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 130852622024784) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175837705) (lf 1144021519011135528) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819193999) (lf 1144013269854847028) (lf 12819193999) (lf 12819193999)) (node (lf 131405532684431) (lf 6567779555349635563528) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641320661) (lf 801737496064311344) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10330573011789929414664) (lf 711647910256951312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103915996995733) (lf 1144027563506270286) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973286937) (lf 720657313769357326) (lf 5973286937) (lf 5973286937)) (lf 794689))) (node (node (node (lf 10000343173) (lf 3424565) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 102258876825628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148511) (lf 14966587472) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852564549) (lf 103365234393126) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624500363) (lf 3244399) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131661) (lf 1144006672785080360) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906121) (lf 14966816848) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429720636300764741676) (lf 6567833613938326896676) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6493974569610265067656) (lf 100066497658934) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 35737416605713) (lf 1116992771199598646) (lf 35737416605713) (lf 35737416605713)) (node (lf 696403) (lf 846774595607740424) (lf 696403) (lf 696403)) (node (lf 17114800375) (lf 1044939579771912254) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563877001) (lf 819734301314039824) (lf 14563877001) (lf 14563877001)) (node (lf 11437260579116744491030) (lf 1004400582565707784) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827037) (lf 846770197963816974) (lf 1827037) (lf 1827037)) (lf 3227913))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 756691603112132638) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1144019321196298398) (lf 1044957720103157796) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7449927751) (lf 1071950180540858410) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460059277) (lf 810742495222071340) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 1071986468652433516) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 882795692287361060) (lf 16040911055) (lf 16040911055))) (node (node (lf 46731190509573) (lf 6442999872) (lf 46731190509573) (lf 46731190509573)) (node (lf 32439284441139) (lf 927851479636181056) (lf 32439284441139) (lf 32439284441139)) (node (lf 9003002017000365523092) (lf 846754804666581004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712016089)) (node (node (lf 1279072873654468628) (lf 9371873810140984098832) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12282306713) (lf 1004400582834143244) (lf 12282306713) (lf 12282306713)) (node (lf 6510321741) (lf 1062937482922655764) (lf 6510321741) (lf 6510321741)) (lf 3178773)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521290481808) (lf 837753097870065688) (lf 88521290481808) (lf 88521290481808)) (node (lf 138001528627387) (lf 122606285127700) (lf 138001528627387) (lf 138001528627387)) (node (lf 843877) (lf 792714903646765076) (lf 843877) (lf 843877))) (node (node (lf 110511187370119) (lf 3490133) (lf 110511187370119) (lf 110511187370119)) (node (lf 11342766217) (lf 900806791725056030) (lf 11342766217) (lf 11342766217)) (node (lf 7822338331541218279556) (lf 950367284923760682) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257833) (lf 129754989854828) (lf 15638257833) (lf 15638257833))) (node (node (lf 13892722831) (lf 139651063988252) (lf 13892722831) (lf 13892722831)) (node (lf 12819243179) (lf 1144008871808598060) (lf 12819243179) (lf 12819243179)) (node (lf 1062962225558880396) (lf 747685508200841224) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846332147) (lf 8781695105466144456742) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893331) (lf 139646433230883) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 9150503904843137646664) (lf 1482805) (lf 1482805)) (node (lf 2023623) (lf 738667310071709708) (lf 2023623) (lf 2023623)) (lf 1148555360443547838))) (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 900806791724777500) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916332548268) (lf 122606687879206) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892547) (lf 801730904363253796) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3342691) (lf 1006739467) (lf 1006739467)) (node (lf 10994736873683535806474) (lf 819747495453573160) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535120437257) (lf 950367285326413872) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 1099008062188847212) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605750796) (lf 918828892922937388) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16040583335) (lf 954862083492184116) (lf 16040583335) (lf 16040583335)) (node (lf 1071978770998018190) (lf 8560027915313891016712) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641205941) (lf 103365904826416) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1261056275853246472) (lf 7600815242275805528080) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12685058197) (lf 1144050653250650208) (lf 12685058197) (lf 12685058197)) (node (lf 14564368537) (lf 792721504877281294) (lf 14564368537) (lf 14564368537)) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3424567) (lf 11074117765) (lf 11074117765)) (node (lf 30239321546759) (lf 113254932676636) (lf 30239321546759) (lf 30239321546759)) (node (lf 11732696719620923932726) (lf 130856850292846) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 16443580645) (lf 1044926383753330726) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957888523) (lf 3178869) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403964941) (lf 900812290893873192) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 134154580099188) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676909) (lf 8560081973902582349860) (lf 15906676909) (lf 15906676909))) (node (node (lf 792721505079361672) (lf 107214866481210) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1369121227708629008) (lf 1144014369366736950) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1728659) (lf 882808890184990728) (lf 1728659) (lf 1728659)) (node (lf 16577880247) (lf 1044942878306795588) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946378259) (lf 927820693310537744) (lf 1946378259) (lf 1946378259)) (node (lf 12819292339) (lf 122604673957896) (lf 12819292339) (lf 12819292339)) (node (lf 1810587) (lf 1044938477173276686) (lf 1810587) (lf 1810587)) (lf 3195149))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 774706001621647390) (lf 57727112241189) (lf 57727112241189)) (node (lf 614467) (lf 950352991003951142) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 855780696961564720) (lf 15638257863) (lf 15638257863))) (node (node (lf 774698310208405636) (lf 3506559) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390243469) (lf 819749694476828716) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 7231754255613330292744) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958095) (lf 846773498109362214) (lf 1958095) (lf 1958095))) (node (node (lf 83418980840616371656237060) (lf 139648916504640) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 63225878470707) (lf 1144024264971190336) (lf 63225878470707) (lf 63225878470707)) (node (lf 680007) (lf 7231790286609372577804) (lf 680007) (lf 680007)) (lf 1007675)) (node (node (lf 1302559) (lf 83567178907672) (lf 1302559) (lf 1302559)) (node (lf 16711590057) (lf 1004407179904008204) (lf 16711590057) (lf 16711590057)) (node (lf 761941) (lf 6493992585651732906004) (lf 761941) (lf 761941)) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (node (lf 352291) (lf 83569326686232) (lf 352291) (lf 352291)) (node (lf 103916399583387) (lf 1004396185324437524) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 855787293226024980) (lf 876647) (lf 876647))) (node (node (lf 110511187370117) (lf 3391835) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318121808009) (lf 1116979577060065310) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 1044951123436044330) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 1062953976402378814) (lf 15638241449) (lf 15638241449))) (node (node (lf 7600770206283894702214) (lf 89620801650718) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879637135) (lf 837768491032854580) (lf 11879637135) (lf 11879637135)) (node (lf 1695823) (lf 103364831543304) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 801734197529428010) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671546515) (lf 7822104113566684741648) (lf 10671546515) (lf 10671546515)) (node (lf 64324987297813) (lf 1117002666804510792) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288981) (lf 801717704855011340) (lf 6510288981) (lf 6510288981)) (lf 1040505))) (node (node (node (lf 4630585349) (lf 3211569) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 92365419511836) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685050028) (lf 122607358967856) (lf 12685050028) (lf 12685050028)) (node (lf 1876069) (lf 90170691551268) (lf 1876069) (lf 1876069))) (node (node (lf 5033517067) (lf 3309929) (lf 5033517067) (lf 5033517067)) (node (lf 11611234443) (lf 837761896110571560) (lf 11611234443) (lf 11611234443)) (node (lf 99135164195684672269221896) (lf 1062972119417978928) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943787) (lf 6567788577942053109796) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316511015053) (lf 98966985769012) (lf 97316511015053) (lf 97316511015053)) (node (lf 1071961176731369638) (lf 837769590544482358) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523155985) (lf 747672310303211528) (lf 44535523155985) (lf 44535523155985)) (node (lf 1117027414004367540) (lf 1098981674983522352) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10268893321) (lf 6641602564839673528336) (lf 10268893321) (lf 10268893321)) (node (lf 16443154581) (lf 1004384089891045384) (lf 16443154581) (lf 16443154581)) (node (lf 1117012018828214424) (lf 882793497424855054) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 3260675))) (node (node (node (lf 13221798021) (lf 3506491) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 954873077803057180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866551) (lf 950352990869733412) (lf 140200551866551) (lf 140200551866551)) (node (lf 15906676933) (lf 792727003643379754) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143965709) (lf 3252619) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403915789) (lf 927833888658145320) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 1099000917376532542) (lf 5302231115) (lf 5302231115)) (node (lf 1648386740300103782) (lf 855787294299766820) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 12013707411) (lf 107214866743354) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 954865381221597242) (lf 11879686289) (lf 11879686289)) (node (lf 102762089264516544363790356) (lf 1071960074534895624) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2039929) (lf 129754989428816) (lf 2039929) (lf 2039929))) (node (node (lf 10671579283) (lf 1143993478645547024) (lf 10671579283) (lf 10671579283)) (node (lf 12819292311) (lf 1004380791624548364) (lf 12819292311) (lf 12819292311)) (node (lf 1728715) (lf 747685509006147604) (lf 1728715) (lf 1728715)) (lf 3326221))) (node (node (node (lf 22541666230281) (lf 3424585) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786647049) (lf 6862999530218191224862) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 122608164323366) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1062946279820984368) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891447050372) (lf 107212048171024) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577741) (lf 9371783753541599313964) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 639585919246123016) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960177) (lf 8560090982201348735014) (lf 16040960177) (lf 16040960177))) (node (node (lf 117110136316053) (lf 109962102308936) (lf 117110136316053) (lf 117110136316053)) (node (lf 92487031319405306755432466) (lf 1144026463994478656) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038938879508502) (lf 765699906978791436) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114816699)) (node (node (lf 10551960982613777367054) (lf 711652310450946072) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 136351657132200) (lf 1071979316256817164) (lf 136351657132200) (lf 136351657132200)) (node (lf 761885) (lf 8560027921910960783380) (lf 761885) (lf 761885)) (lf 3522841))))) (node (node (node (node (node (lf 548869) (lf 3490077) (lf 548869) (lf 548869)) (node (lf 8191210140627843104918) (lf 6715389545532692463640) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1531963) (lf 1004396184921784334) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 8560036929110215540756) (lf 778319) (lf 778319))) (node (node (lf 79791760605864921497911300) (lf 3457357) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 819742000042917918) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681115943859833552900) (lf 1099000915765919782) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757368004680) (lf 1062947379332612146) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9961593089371192508422) (lf 107212585041944) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 6936768500368374268044) (lf 94564442964012) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 6567707497755597504520) (lf 130305886871693) (lf 130305886871693)) (node (lf 130857723297968) (lf 1044938478783889446) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 7822230218758660702340) (lf 1144026468625399884) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 133603213631667) (lf 1117009263874179136) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777815) (lf 87970326118412) (lf 1777815) (lf 1777815)) (lf 2089087))) (node (node (node (lf 1597575) (lf 3260711) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 7822338305145354944536) (lf 1466531) (lf 1466531)) (node (lf 9224227824150620029098) (lf 1004407180440879124) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 1098981673104474132) (lf 1892581) (lf 1892581))) (node (node (lf 6198790635083801870468) (lf 3473761) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879653513) (lf 774711499179786280) (lf 11879653513) (lf 11879653513)) (node (lf 13490512007) (lf 1071979318270083114) (lf 13490512007) (lf 13490512007)) (node (lf 136904835670185) (lf 1098986071956291652) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 26939175854089) (lf 107213658521640) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819194023) (lf 954862082686713908) (lf 12819194023) (lf 12819194023)) (node (lf 100948774286038799349235726) (lf 1098966279136378888) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528305913909) (lf 1062952877561839658) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6715326495144419672198) (lf 927820693310242832) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170901) (lf 1117004865827766348) (lf 12148170901) (lf 12148170901)) (node (lf 8120967257) (lf 1062952875548573708) (lf 8120967257) (lf 8120967257)) (lf 8523620417))) (node (node (node (lf 4630683653) (lf 3227955) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 1144013269854748700) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738356211743) (lf 14966816928) (lf 35738356211743) (lf 35738356211743)) (node (lf 7852630117) (lf 765703206855852070) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3342701) (lf 11476787339) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 954855485616947240) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147913) (lf 122608298721342) (lf 128106595147913) (lf 128106595147913)) (node (lf 59930564993069) (lf 9002758795676143108132) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 97316510998665) (lf 878304194132918326) (lf 97316510998665) (lf 97316510998665)) (node (lf 1450033) (lf 927841584031465526) (lf 1450033) (lf 1450033)) (node (lf 44535388905489) (lf 7010555456314998652936) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121147447) (lf 1044932977064804402) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805780617) (lf 6862999522521609830416) (lf 10805780617) (lf 10805780617)) (node (lf 9002857884217955877012) (lf 950352988990685192) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 614427) (lf 846767998940528654) (lf 614427) (lf 614427)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 12282290311) (lf 136347495694364) (lf 12282290311) (lf 12282290311)) (node (lf 17114325175) (lf 122608164306980) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 93469226434602) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136398098436) (lf 3375485) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915460059301) (lf 1144006672785342504) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772278987) (lf 134155384815696) (lf 15772278987) (lf 15772278987)) (node (lf 16040943823) (lf 1071960076413943844) (lf 16040943823) (lf 16040943823))) (node (node (lf 29139004497941) (lf 116561319460928) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686289) (lf 1116994970223116346) (lf 11879686289) (lf 11879686289)) (node (lf 8117540287063797563540) (lf 1062924286098538504) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130793) (lf 1098986069003206724) (lf 16712130793) (lf 16712130793))) (node (node (lf 837756402512576650) (lf 918813495263854608) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12282405033) (lf 950352989259120652) (lf 12282405033) (lf 12282405033)) (node (lf 2056347) (lf 855771900063236116) (lf 2056347) (lf 2056347)) (lf 3375377)))) (node (node (node (node (lf 155659) (lf 3440927) (lf 155659) (lf 155659)) (node (lf 88521357598865) (lf 9371756720948718764056) (lf 88521357598865) (lf 88521357598865)) (node (lf 105016045559987) (lf 122605076611086) (lf 105016045559987) (lf 105016045559987)) (node (lf 2089183) (lf 6567833605142233874452) (lf 2089183) (lf 2089183))) (node (node (lf 84122371432583) (lf 3391829) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879653543) (lf 837756398552432670) (lf 11879653543) (lf 11879653543)) (node (lf 125908377247941) (lf 116011094589482) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196222757233557544) (lf 107764757299268) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 113809185431687) (lf 13086752796) (lf 113809185431687) (lf 113809185431687)) (node (lf 8707709974640019669132) (lf 7822320301741961707564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 8707529810309797806088) (lf 130306960629901) (lf 130306960629901)) (node (lf 1990771) (lf 8560172046994641551398) (lf 1990771) (lf 1990771))) (node (node (lf 2080579607) (lf 1144030866671910996) (lf 2080579607) (lf 2080579607)) (node (lf 8929043885775664726162) (lf 1144050653250650176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827015) (lf 1098966279404814348) (lf 1827015) (lf 1827015)) (lf 140204578824383))) (node (node (node (lf 1335443) (lf 3162411) (lf 1335443) (lf 1335443)) (node (lf 55528088969221) (lf 1143997876692320280) (lf 55528088969221) (lf 55528088969221)) (node (lf 9224227823600260169882) (lf 116009483894820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 747687708834709540) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793767399558) (lf 3195235) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1400875) (lf 7822230227550390878248) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 116011094638640) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 134151156957264) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361882121) (lf 94568939257900) (lf 44531361882121) (lf 44531361882121)) (node (lf 16040583339) (lf 7527172400960118521908) (lf 16040583339) (lf 16040583339)) (node (lf 1071978770998051014) (lf 846766899026231304) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905641320629) (lf 9002812845468741419056) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1261056275853262868) (lf 6346436645261274316816) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 99517816152213) (lf 9372062995410194464846) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901657) (lf 6124985643284297842702) (lf 8120901657) (lf 8120901657)) (lf 8120967233))) (node (node (node (lf 11074084997) (lf 3506485) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 102261024309276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216705591) (lf 127558315409512) (lf 69823216705591) (lf 69823216705591)) (node (lf 7852564517) (lf 855775199403425830) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416811) (lf 7527172394363048755240) (lf 59926672416811) (lf 59926672416811)) (node (lf 1044953874296258756) (lf 127558315638888) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726093) (lf 846773497975144484) (lf 15906726093) (lf 15906726093))) (node (node (lf 792713258540826760) (lf 107214598307894) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 35737416572945) (lf 1144014369366474806) (lf 35737416572945) (lf 35737416572945)) (node (lf 1745107) (lf 801715505831755784) (lf 1745107) (lf 1745107)) (node (lf 16712130791) (lf 1062953978281427006) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969714099905612644488) (lf 837748699823554576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437512784544503578662) (lf 122608164077576) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810643) (lf 846773496498749454) (lf 1810643) (lf 1810643)) (lf 3293449))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 1384489) (lf 756691605259616286) (lf 1384489) (lf 1384489)) (node (lf 4362592305) (lf 1062972118612672548) (lf 4362592305) (lf 4362592305)) (node (lf 7449927719) (lf 1098971778305130538) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787525) (lf 3539325) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304812884139) (lf 7527082324569524437036) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928820162635) (lf 1099008066416705644) (lf 59928820162635) (lf 59928820162635)) (node (lf 1958119) (lf 1044925280483409956) (lf 1958119) (lf 1958119))) (node (node (lf 46732801187861) (lf 13087014976) (lf 46732801187861) (lf 46732801187861)) (node (lf 63225610018867) (lf 954873077803057216) (lf 63225610018867) (lf 63225610018867)) (node (lf 729159) (lf 720657313635139596) (lf 729159) (lf 729159)) (lf 1121531563521933528)) (node (node (lf 1279072873654468620) (lf 954842292282884112) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 16711606441) (lf 116011094343692) (lf 16711606441) (lf 16711606441)) (node (lf 794717) (lf 1071944682177413140) (lf 794717) (lf 794717)) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 10805772432) (lf 837753100017549336) (lf 10805772432) (lf 10805772432)) (node (lf 103916399648939) (lf 1004392886789505044) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 8560081965106489327636) (lf 876645) (lf 876645))) (node (node (lf 84122371432581) (lf 3539285) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637749927) (lf 927828389891932190) (lf 15637749927) (lf 15637749927)) (node (lf 8412634141899923931268) (lf 1004410480452206634) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915977) (lf 130854501482606) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671480971) (lf 878304192522305566) (lf 10671480971) (lf 10671480971)) (node (lf 11879669903) (lf 6863008549512073887796) (lf 11879669903) (lf 11879669903)) (node (lf 1062970472097464460) (lf 765699906710355976) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662515) (lf 9003056034351061729318) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671562903) (lf 139648916504672) (lf 10671562903) (lf 10671562903)) (node (lf 29140480991253) (lf 927851480844189768) (lf 29140480991253) (lf 29140480991253)) (node (lf 1630359) (lf 846767998806310924) (lf 1630359) (lf 1630359)) (lf 1148555359906676926))) (node (node (node (lf 872488965) (lf 3309867) (lf 872488965) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 86867861291036) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685099188) (lf 116009886548010) (lf 12685099188) (lf 12685099188)) (node (lf 1990891) (lf 103365100175396) (lf 1990891) (lf 1990891))) (node (node (lf 2885787659) (lf 3178857) (lf 2885787659) (lf 2885787659)) (node (lf 90068884532266470469812234) (lf 819747497601056808) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729259970569) (lf 1004410480854859824) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 1099009161700474990) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389090457605750792) (lf 918828887084392492) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16040386703) (lf 1116991671688233012) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092016033906830) (lf 9002749773083725561864) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641074869) (lf 1044938479454978096) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10268893333) (lf 7822176171160722800656) (lf 10268893333) (lf 10268893333)) (node (lf 16443220149) (lf 122605076635662) (lf 16443220149) (lf 16443220149)) (node (lf 16711885001) (lf 801728704132038670) (lf 16711885001) (lf 16711885001)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 3359035) (lf 13221601413) (lf 13221601413)) (node (lf 10846928731713944436742) (lf 6442975260) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 11732696719620923932702) (lf 134154579869812) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 15638241477) (lf 1062940782262845478) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143932939) (lf 3277173) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055082509) (lf 7822338313941447966760) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258696) (lf 134155385405556) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906480301) (lf 9002803831672416895012) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 900827140340645946) (lf 1204243) (lf 1204243)) (node (lf 1369129474381414416) (lf 900822184887844922) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1744981) (lf 103363220471816) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 1062957276816310340) (lf 17114783975) (lf 17114783975))) (node (node (lf 1946378251) (lf 954842291477413904) (lf 1946378251) (lf 1946378251)) (node (lf 12282388647) (lf 1044957718224109576) (lf 12282388647) (lf 12282388647)) (node (lf 1827019) (lf 1062952875682791438) (lf 1827019) (lf 1827019)) (lf 3244301))) (node (node (node (lf 11208417415) (lf 3342661) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663433) (lf 774706003769131038) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 1004396186532397094) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 882802294725836848) (lf 15638257831) (lf 15638257831))) (node (node (lf 918813498284261508) (lf 878304191582781456) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304007577765) (lf 819749696624312364) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625501773) (lf 630578719991365640) (lf 59929625501773) (lf 59929625501773)) (node (lf 17114718443) (lf 7010555472807673069606) (lf 17114718443) (lf 17114718443))) (node (node (lf 117108257235091) (lf 139651063988288) (lf 117108257235091) (lf 117108257235091)) (node (lf 92484965266054652776169490) (lf 954875276826345536) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 679959) (lf 666609716033650700) (lf 679959) (lf 679959)) (lf 8523833403)) (node (node (lf 10551960965571011592206) (lf 83569326391320) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16711590041) (lf 1004410478438940684) (lf 16711590041) (lf 16711590041)) (node (lf 6241820701) (lf 846766899831537684) (lf 6241820701) (lf 6241820701)) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 1116976278525181976) (lf 417827) (lf 417827)) (node (lf 138001394393259) (lf 950356288330924052) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 882808890990297108) (lf 942183) (lf 942183))) (node (node (lf 110512261111941) (lf 3318163) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104984289445) (lf 1144001175226941470) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302198343) (lf 1044957720505810986) (lf 5302198343) (lf 5302198343)) (node (lf 136904835899593) (lf 1098982773421408318) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187857) (lf 107212987695134) (lf 1187857) (lf 1187857)) (node (lf 16040468647) (lf 837768493180338228) (lf 16040468647) (lf 16040468647)) (node (lf 61028331806795) (lf 87970057682952) (lf 61028331806795) (lf 61028331806795)) (node (lf 9224480056519836713138) (lf 855787294702420010) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 684626314640162832) (lf 12282159251) (lf 12282159251)) (node (lf 1387172460461703188) (lf 1144024264971386952) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5973385289) (lf 855787292689154060) (lf 5973385289) (lf 5973385289)) (lf 1040481))) (node (node (node (lf 1409392645) (lf 3244337) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 94562295316508) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 116010423418930) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1044925284241702948) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3342697) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 9371783751342576058408) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485877768) (lf 1071979318672736304) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846250155) (lf 846768000416923684) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520417992841) (lf 107214463828020) (lf 88520417992841) (lf 88520417992841)) (node (lf 1071953479747289230) (lf 837769592691966006) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750412361) (lf 8560036922513145774088) (lf 53331750412361) (lf 53331750412361)) (node (lf 9150688575524852891828) (lf 855787295239290930) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88520954912905) (lf 774698305040252944) (lf 88520954912905) (lf 88520954912905)) (node (lf 103915996881045) (lf 116009215262728) (lf 103915996881045) (lf 103915996881045)) (node (lf 761931) (lf 1062937482520002574) (lf 761931) (lf 761931)) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 3162431) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 109957605818396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819325087) (lf 1004396186398179364) (lf 12819325087) (lf 12819325087)) (node (lf 15906676901) (lf 801734202898137130) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 9371873823335123632168) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291179273090748661770) (lf 122608700489796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1648378493627318350) (lf 882808892064038948) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 12013723795) (lf 1144021520219095098) (lf 12013723795) (lf 12013723795)) (node (lf 1450157) (lf 102261024358458) (lf 1450157) (lf 1450157)) (node (lf 102762974726248130400632852) (lf 1098981672299167752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131113) (lf 130854501072976) (lf 8121131113) (lf 8121131113))) (node (node (lf 10671579275) (lf 7527172381168909221904) (lf 10671579275) (lf 10671579275)) (node (lf 16577454263) (lf 1004384090159480844) (lf 16577454263) (lf 16577454263)) (node (lf 2056403) (lf 765699907515662356) (lf 2056403) (lf 2056403)) (lf 3162383))) (node (node (node (lf 40133852274697) (lf 3457353) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128485) (lf 810734798640676894) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 1004407181648838694) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 1071953479075741744) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648401540) (lf 878304192119652376) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460010125) (lf 900814488306450476) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 720657313366704136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040927409) (lf 9002812839971183280166) (lf 16040927409) (lf 16040927409))) (node (node (lf 117110136283269) (lf 109964249792584) (lf 117110136283269) (lf 117110136283269)) (node (lf 92487031319406406267060242) (lf 113256140750912) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1777875) (lf 792721504743063564) (lf 1777875) (lf 1777875)) (lf 16846315707)) (node (node (lf 86441664369572064459407374) (lf 756688304577249304) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 136351657132184) (lf 1099000914021089292) (lf 136351657132184) (lf 136351657132184)) (node (lf 14832804045) (lf 6494001592850987663380) (lf 14832804045) (lf 14832804045)) (lf 3375389))))))
set_option maxRecDepth 524288 in
private def p29380 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5bc07280b706df3f846a142418ed21c3211fc241047e0bac15182470e1908fe12086c7054635941448d3d0cd608fc6a7826f1a863f6c7ec836f10621edc411825b001a1b046b3863f0e4d1b067ee82418d8e0a8c6b282891a7a19ac11f8d4f04de0e541238d49044224dc00c801b006a015402e824100b233dc6b18d0d08e6190c1cd8d571ad61b046a18fd51f7e3eb41b7883309da13ec3dd8d671162189435586d88d8305646b1864308e619ac36086bb058e1b6420884ed1ac20f2c12c882110461ecc3db886d116e2114243868906fe155c3ae870f0e7d1b066b18cf71ace145427d86c0926f1b1c1518d65051234f4335823f1a9e09bc1ca82471a92088412886290c7a197c33286631ace358c6b584730e22355c3938d43115e030c16380f50822047c6b08355079620fc12c88b58f762092457c22104a219946b1865f1ace091c6a48cf70a2a13ec49b89c08e4f3f9c35788390c4a1f1c45a46c7872a091c6a4822105921b1c7eb8d428d8f1b1c15182470e151b1e1ca82c9051234f411f8d4f04de0884198832f19fa358403383cb04ae208441187b30f6e21b445b87b5108a22bc3638251006a015402e805919ee358c68680b508e6056400a46c7854635941448d3d0cd608fc6a7826f0c7a197c33286631ace358c6b584730e221a24312837f0e4e1b1c00284869fcb1b3427684fb1f2a358a7efc1c11a3d14b623c80750a5a19e4256423f872a088411f8d0d00b23f94128862b1fbe3daa7f5c2cf1fd33ec46a14fdf82ba0e547ef4fe78d5e0aca7f2c23f1a1a09bc1ca82211fc2350c14482a31fb634f46b283c91fb219ac7b5882f0e2e1ecc6b588b70c821a243ae8d1f03820ffa35bc6b70d7217a27ecc2c9048e3f646a44fdb9a860b2413782471fb635227f1c82111c620ea7efc3ed030108fe11f8d431fbe3f861738d569fbf0e541108fdf0c5218ac6ab8417072200a41634fdf872a0884128801900363ec41c88637058d3f1e02a8cf70032091c6a4822105b6355c6b38fa5882e3f1a11fc395048e3524110823f1f4a3f5e16682cf19ee359c02a865f04a13e961ca8fd7079208fc1518d65048e0a2469e826f1a9208847ef862b0cbe19941208fa5071e359c6b184ed00521abc27d82b319ee20bc07c87b3023e20ec1aa4fdf872a3f7c6b586410cd60884128801b006a015402e838f19ee358c31b84731f5a13b427d86d91acd3f7e11086630e2e094400d838e847f09bc1ca82c9047e0a241518d3d1aca19ac7ee8d670d5e18fc159882f0f6622dc344875d0e4a35ac38b873a9fbb0c046ab4fd784de091c6a48fd705923f6e14482a31a7a3594335825910461edc4188fd99f7e0acc67b86af0606359a7ebc3951fab09bc1238d4904420a241518d3d1aca19ac12c88230f6e20c47df8cf700aa094432f8d670d5e0b3c1594fbf816e0b3415842479f7e091a7e9c8231fa3239441848d58e56210c47188d49f9f05641bb4fcd816e0ae435886af1ad23e8637e8d668f7f1efc42443ab84420eac7d04fcb88ee017433284969f9311dc02e866509313f1e35d82c69f8b16cc2b547f18f861fc27e1c8e3105d3f0612c83790a37208c47288448a2b146c2e885149f7f0bcc6ab4fbd918a3eee44f87da9f731f5c7dac8dd10e1091e14d82211f66358c7da82471f6f3ea4125424780b2343402a8cf7006a006c23982210c5618f432c865f0cc6091c6b28d671ad613ec2ac848710da1ecc410882f115a3edc6a1821d0d5e02dc16a82b7080e10ee21d8d569f6f0c6418b83131ad233f469e86ad0cd2019c10d862504be1c441e4838f1a9d3ed614d82211f5209227d9c22100ba19941264faf91ba206249ac64b008a08e2360caef126a0e5c6998faf04a2092c6a482a3051224cc6b240cd8d8203341634faf9f5e343414d824b049218a433180191ad60b1c1cd8d4f1f63105c6ab4faf80b20a6c1244937868e1a0c49a82510cbe0cc438349339a7a1a0c1a382791f522bbc3358933126a24dc00d803500aa017402c8cf71382358c68686431f5a350c198870a9f5b02dc7d587b3104220bc12c82b107920db4203838b1a9d3eae3e9886d01ca05bc2434fa98766355a7d3c7bb116218927d2c63d0cbe359c35782b31f471b3441788e311813e86207838b071a006c3158250938333dc1a38cfd029e048c4e04f9f843a019c12d4f9d91e6202a69bc0650cd6096a43fc8d310fd34d613c82711a6934467ce8d11072e34da7cec39b073234027cdc60d1f093ae610d8219043a3ae265bc0c305c603d265ac4c90986166a5faccb7196a166a5f9cbf317ea166a38cc59b0bd21c6431d877b0eb53e663c0877f0c753e5e7bd820d03bf077c01944d98cd60972269c4d90b06134a7cac4770ac6198424d468f91d6223a346c68f0c2a1a327c9c1df019d3e4640088eb11453e3e26e84fe9f1b38ec14d8e769f1735e414d8d7e9f13183425184e10a613e1e15d835b06813e1625185349f071df43cb4f818efa1c741c84f7f901623cc3fa48f5902622a447a442783b2102a20ec41d01960b1a212c4270bce10927bec6690d621b7a7bdc19d03ba08327bcc60b03a63dca7bbc1e1040d3dd622083d186da0f427b9c4471ee3064c0fc4f6f8c0a181c5d54f6d818203142f44f6b82ba0e3a698c219046933d66988041007633d2698cd93006e34c27b4c05301ed) (q (ReplayFast.packedGroup 6 0x26f42038d57076610d23eac8af1a86088435786b11ace35a432f87d4937b087415982b10c420024007825b0a360df2438c8af1a863f8405b88708fab094419c805513791eee10e8821105e096c00482b48e4f23943ea400d8f761c9c6a7800d005200644578d3d1a86087411f826f04420a8c1d28d6504a219ac315825907920e3a3ddc7271a9e00340598019115e350c10e8fb70442208c3db8831056a1abc6b3865f074a0942393c00d016600644578d43043a3edc110872710461edc41882b50d5e355c6b3865f1f8d1c9e0598727001a00644578d3d1a8608747db823f04de0394110825904b63e7c1e483cb001633f46b08117067235a435882b5106220cc3db87bb1196211c36e878708da101c1be8ff90e2209443318d6a801b34f411f89c7115e091c059800d1a9e3f8441987bb108e20c43db88cb104620bc3d988b7107634f46a1821d1f6e08fc13780e51a92096412d8f9f07920f2c0058cfd1ac2045c15183391aca35a435886dd06a61e1c236840706fa18643d286889fc322bc6a1821d1f6e0ad47e9c6af1aae0c046b34fa9906622d47cf400d801a355a393cd3d138e08fa006c23f016600a44578d43043a3edc1808d670d5e0ad441887b7104600341e48fd2801b0c046b3823f047622bc69e8d431f6e09bc110838b071e101c38787171ad6191c4e3821d04b600343934aeb8d6235a24e3c66b054635923d8c7b1002926f667b8fb701ca091c6a48cfd029e048c4de48af9fc22bac35e8fa9138e101c11f82a31aca3edc11082c70032030c4574aeb9f522baa7f2c7b500292bae11f82a3048e271c203822115d61c1c32f86bb04a200641634aeb85d63faa4e3c23f0546091c3858fe51a9e0e947db80e50662271c7d88aea938f33f407282471a920ba415d8cf7029e048c4e34feb848e08fc15187068407080c68f4fe59fd63fe411f82891a7a3f941e58d611fc23fda7fcc23f051234f410d80e507760ee46b58d0d0e2205641be4ff79f6e039457584111aad3f967f5823f054635941448d3d0cd6086c7db826f01ca08841bc8fcf06ee186431087111a1a002c6b58059078a0974331825110420bac17487b31ace33dc4608fe49fd708fc13782891a7a0a8c6b2866b108a1edc4118fc18436096412d83cb00ce35841968cfc9f6f08fc13780e5048e352411082c91f6e18a432c865f0cc635946b38d6b05b60b3c67b8d431aae030c16384071fd610446a78d61043e1c441448d3d0cd60f2c7e04fb79aae0b241108fb7006a3f1a7dbc2c9048e35241108fb71ace0b6c7fb4fb7859208847db8ff799ee01547e34ff580aa08847e34ff388ee126e286849a9fe311cc3268559090d3ede1648fef1a1a3edc6b583c108793fbe1108059077e09427dbc2c9048e35241668d4304421aec7db8fc787660942284c5090a0617a27dbc2471a920b346a182c901ca088400c805d1f8e0b1c6b18d4f080e11cc3268559043e1c440ac837d10861ecc3f6886d02e6037c243423f844208fc1648fb7047e091c6a4865f1ace0b6c67b8d571fdb0ecc7ec423f847e355a3fec8e310851f263e487fc9fbb211c46e88329fb73f7c2024aef866633f2499c4770935235e43988cf11ad08fe1d9823f1ad603943638d630c9a24cc32f8d671fb233dc28a84fb15de0b9c49b8d429fb3088402a82ff049124de357821d1fb124ce11f8d6b0d8e358c32684730442092c12782e705fe0c0401a80591a8633dc6b38d0d043a02dc35784fb0ab20ad4243882f11c621b211fc2210cc608fc6ab83c105ce092a3e1c7d50d83239441e436f8cc608841b7423f8cc6088411f836f8776092a11fc663048e08847ee823f061a01541dd824e847f350c7ee8d670d5e08741e082ff0d8e33dc6b180b709f6192449940e5847e1b04164836f1ad63f74072436f872a08fc11087c3049e0164686805519ee00d436082c90d8e358c23989370c9a355c17383011a86359c1b780b709f60ad47e18faa8f871b0443886c1059208fc32f87c31a86359c1b7863d072a1b1c6b189371fb302dc27d89338d9a23043d9882f05691b0611f8395048e3524110824b0492197c02a8d6712661b0211fcd57072a3f6449b823f0867101c2194fd984de24dc11f8407072a08841648fe11a863f646a78289054634f46b2866b1aae0bfc1808cf71ace02dc357863f1fa60ad41e4882f071a1ecc38b88b71ad61c943444fd99fc2350c1648937047e0db46ab82ff060233dc6b380b70d5e3f4a7ebc4af09313f4e6a1826f05120a8c69e8d650cd609647e982b49f5b1f1c46349c191c6208249bc21b1a7a0a2410e8d43072a088449b87c30cbe0bac1254937843e353c10e8d4304420b247e382488f873f84360423f872a091c6a48221047e1f0c164824b0492197c02a8d6712670b6c67b47c3872a08fc11087c30cbe3f7412547c3847e03946b586c11fc2350c1b78d670c8e0e543638d630f8621c667b82ff1aad1f0e05b84fb1f460ada363c22100ba199412746c19ace0e541238d4904423ecc12582491ac6196402a8d6519ee145427d89c112660cdc383436f9ace0e541238d4904421ab43578d691a863f847d982491ac6015467b8515066213ec4e040e59ace0e5411086630496093c01a805500ba016467b8d631a1a0394357836e81cb359c32484fb08e61b3446188c50f761f0c43887db090e) (ReplayFast.packedGroup 6 0x3f1c67b80411aae0e8c20b8d430d5e02dc15b856110660e7446e8d0d103208d41378fdf07f53f1e0088fc705f2355a7e3c00d1a663f1c0228d0d1aae0e9c21e4fc79f8e3f561ca843d1aad3f1e0068d3307563ec46b5864f094e086411c8fe9102a238c4178fa51ace003469984a7080e08647f34fb79f8620527d8c22707521c5c1c74fa58022355c1d1863690eb227c43a49c7938220521d5c4a7001a34cc5e98bd50052006c0b083ab0592355c20b841b1a860b441698cf71ace03f4438c5070a1e17a21d5cd57001a34cc0ae8d0d008a129c1c18407002208645e98bd50f6e105c6a18561073a35ac31b8d671fce20cc46e8819046a09bc1fe87690ed635941d582751a7918de17d843c8ac30034699821904722054471882f05660ac435880b91ad20c9467e44a7938e10dc6ab443b8dfe1c046b48d670cde1ab40f3c7890db901e6164843a8023089c0068d3304322f4c5ea8d49002209bc138827f1a7a35941eb867704da0084011807900ee079c1c58393072a0e9c1d4862b0c6e1c6c6868d6b15e6166c022864f04721db440e86a9113e12bc65a88751ac6100623985590909079e6a4800d1a6600441388d3d04de0f5c113827f1aca19dc136807700f2008c5e98bd51f4a18ac38d83850b361db420085b90d5100466a48227001a34cc10c81e707ae129c2038fb11a860b2c4388fb704da355c14b83a30f6e106c6b28fc70c721c3c1c487171ad6158440a88e3105e22b446d8011017235a419b8cfc8ac30034699821917a62f541198235073a00d402480411a1a00cc6b18cf71eda15840c44fc7801a34cc165822704323dac7e38d0d1ad2011419b823519fa205405c88e3105e0ac27dbc00d1a6618cc33d86771ad235943228fc690e3101c5e98bd5002e008c03c807700e63edc67e871b0e2e0e142cd88711ad53ec67d884a69f8f089c0068d3304320b2c35882b31066237440c8233046a0e540228f6b1a193ede1eb822700463e964e3838e94f702e446d4871801a34cc3278219059602e4158883311ba2064119839d1a1a07140c044a783ce0f5c1138a7b10e2008c2534a7b83ce0f5c1138633138e0e32438cd4903ce0f5c113800d1a6608645ea826d052e359432288711a860b2c6ab83a3071a0e2c387871702c2057c0ae8d6b1a1a01141ce8231102a205c47188e5105e22b441e80111ad20cd419b8d61041a33f405c88db06a622be221844114f500463588669002121c60f3887107ae0cac6ab822707460e3431b82c705de1c1a438c3d7044e00a4253c9c70715079e69e8d49044e0034699821917a62f5443888e3102a355c1d188af0f6e08d401a80010006012402280411ac6343467b847702ba06040c481c5036e07042b08fa50c561c7438d8f6d0b3600cc2538075092e14142f4841903ce0e2c1ea820a9f4b0574113800d1a6608647b583910792101c20b82571a86208c7e882b08f6f0e8c0068d330c9e35ac38b87b6915f089c0068d3305920b5c16582d919ee350c6b380c31f491ede0068d330c7a19143db8d648937196c0068d33006a012402280411ac6343467b84770ac6126a438cd3d1a9221c445789c78746355a438c82f104200346998219079221c412b861d0cde00240338d6919fa3edc15a89c69f6f003469982cb138f0cc46a148af9a7a3524113800d1a6622bc1c589c7001a34cc20382191fd226f6417882105660ac430e800904b522be4178d3d1a92089c014815d1a1a22bc4de838d0c6e1c5c6b58af31f6e0b1c6ab82ef1f8d3f4e27686cc9f6f00346998219073a20bc4108d430f760acc15a866f001202dc05c8d6904ae33dc67e8fb71aae0c147e3c7831acd3ede19c8d6108822bb2579c00d1a660b2416582c71a8526f60068d33137a271e1658fe8937b101c0068d3304320acc7f448af801a34cc41788211a7a352410c861d04b2096c004806719fa22bc2038fe911b7086416582b0915f057468680291a92089c1c6871d0e361c5c6b588af1ace0034699839d001a34cc10c86ab17aa236c6a186b1059635a415883391ac2110422787951659236e16382ef1aad22be35786ad1a860cc46b44871801a34cc10c83c907ae34f413882588fab1c046b247c787ae0ff23dbc7690e751ece368863a8dbf158c3a1451d848e358a219c07904d90eae1eb82230e2e1d941c7802302be09b433f859a848f00346998397073234346b5823f80b63e52006c23f05120032101c7c711b5004615a80110c49078e46e88ba81cb07940f18032801b355c11f826f1f6e22bc6a18d3d048e0a8c6b2866b04061eec3d9883b1a920394006835281cb08fc1378fb7115e350c69e82a31aca19ac10187bb0f66230445b830105fe359c67b863f126e1a2c3668d63095e13b47e5400d801a03941ea83aa81cb00341d288af048e3edc0728d43043a08fc6b0833d0a3a10cc7ea451d88921bcc5794203801a0e941238fb701ca352410187d51ac211bc5764203915e3f4c6a1400d9a7a08fc1518d650cd622bc6a1821d04de353c43888310f6e208c12c8f9f079633f46b0800d0d620ce46b4400d9a9e34f411f826f115e350c10e824705463594335887110621edc4118259079635847cf8cfd04b60184465882f0f6620ec0068fb71a920ce46b483550dbe047c28e8203023921c669e823f0546359433588af1a863edc13780e510e2))) (q (q (ReplayFast.packedGroup 6 0xb4c334850888771db42cd40ff85ca350c0088d4f02b635ac388800d1a660e640038d6104320f2c1bc8849119e209c41a843b19fa0c946b486b10cde03fa21dc0b900ce10ec15c42e58022353c0ad8d6b0e2200346998399000e358410c831706260c6467e8d3d1ad20f2c033866f06f2146c12f415b801a34cc172815b0c961914284c7d51acd0ef630c8615043220944238259045a0de2172c61d05ca35a42848fa085cb00446a780071ac208bc69e83cb0c3a188c355800d1a66086435886ad1a86359c112831705ca126c67e806704be208c47287b5077a101c1638d57016600540ac8d0d07863fe21dec00d1a6608641178d3d0c3a00446a780071ac20f2c3588d43062e33f4033825f1046239442286ad1ace0b943108fd506f108be189831f15d6350a0adc0071ac200446a7800d1a6608640ad822f07920f2c69e8313063e0c741478d431ad233f420486690172359415c88330e0223746b3881905a60ef2117c22f1ad20c7c69e866b0dfe3592117c61f000e35840088d4f001a34cc10c866f0cd234f46b28313063a0a4c6a18cfd081202e415c883311ba211c1bf837902b20e5468687691fb5056e1178d670a12056c6b44509800e35840088d4f001a34cc10c8319063e0c946a18d3d19fa14741e58067106622d412f415b845e359c0038d610022353c0068d330432142447288310a3a350c18b831319fa34f403383cb02b6097a28ec21908120b4c7f34509800e14746b0422f800e35840088d4f001a34cc10c87011aca08bc6a184090a1234f418f831d1ad233f405c82b91062239428ec8cb03cd14260038d610022353c3808d650936355c17d822f1a8610240068d3304320f2c13a82591042208c47188e5102a20c411b8fcd05720e5c67b80b30172343467e805309b304f407a422f800e35840088d4f001a34cc10c831706260c6467e8d3d1ad2019c1e5827509b2056e412878911ba233436e40ff84be002415c4007801a34cc0ad80ff1a86001c16582d31a92359c18d8d3d04ea1f5207fc15b001a34cc18a83271a9209c469e400782b600346998219000e237441980ff1a9209c469e833506663f1a003c15b04de00446a7800d1a66086440c8825116208bc284831b06420c8c69e8cfd1ad209d403386b10cde359412f83c9000e35ac3b483bd07fa359c1ca849b0471001e10c83990e22001c11c43bd801a34cc10c876907791426117881902b609bc0068d331a9209c413f8d3d1aca0cd42848708877b0ff41ca83bd126a3432284c0111a9e003469982190a1235ac1cc8239008a01046868cf71aae0ed4182843c8a130f6c0068d3304321da424d8239072a0ff2117c8470f72056c13780111a9e003469982190c32193c322822d1ad635941178d0d02b20dec1e48d570ed20edc1fe44c9876e10d2117c00d1a66193c6b5864b1ace19446b1815b045e186c30b821900b6158c7ca84ed0a1a33dc05b82b5106e227c3ed80e30992352418d83211a7a33f40338015077a055c0c444c982b60034699827102462bbc69e415b8022353c0068d330432056c69e831b064e0cd41998d491a8635a467e82cb0d623e94419883911ba218c40c88c71fee0e541cb83991a1a35ac209863d0ca21914261cd631aca158c3b48742882700446a7800d1a663fdc1cc8d6b072e343410c8235006a012424d8d631ace3f4c7ca415b8022353c0068d33043214746a184131ace192c35782d30c6e0e541cb83991a1a35ac0ad836d082a237441982b50006002411a89c704ad105610c8819104a08d4000825682b7003469982d30c9608645e98bd51fce26f441988e311ba20544128235006a0004024804104b6095c6b18cf70cce19ac1e484770cc2158c7ca850b1aca12640c5850503121da426484c3036e00bc0ad87188827355c28e8d43001a34cc10c8fc1080e104c1658d4906420c8c67e8d6901721ac43378fa90571104e6ab8fc1082a104c203851d1a8600446a7800d1a66086431b89bd072e0e644718d0d1ad62054284849b04693f067e086371ff70e5421b46378a3a350c0068d331fee1eec40a8cfd11c60ce431b8d689f830b2421c4007800e189228ec0111a9e00346998225062a0cbc6a48d690cde3f0441088e31182205428e82d705b233dc6ab8d6708223faa28ecd690022353c0068d3304323fdc1ca8d5708223fe46b3864b0d5a1b3411a84ed009214727fcc2ef08693fde0068d33043208c4119803500920114020864b0c9e358c6868cf71ace35ac2868f949fd71aec06182f1058d1b0636088169fd3196c36c4509801a34cc5e98bd50a11032e06585e881ff0c8c575800d1a66086419082b5017233f207dc0fb003203fa284c6510c96358c6b3805b0a123e527f0c71b0b353f7e330873a8c6f1ac431b4fc79ad233f47d2c6b10f6d1eee03382190f76096c30a861d04663edc3db47bb8432208441188e311ca205441882330c2e1ede05c82b48c6f19bc3dd40118022355a253c61d0d9910ee30e825e875711cc27d848680230eac1eb83d5094e0e0420380110f6e105c6a18fa50c6e359c21d8cf705f210f221dc00d1a6608646b08d3d1fce20c447288cb1066237440c8041046a09d421d8d649f4b0eac25383810ac30b2421e43ab894e00346998fa51ace0eac1698fe887573e946b3800d1a660eac7d88d6b0c9e129c20380110432) (ReplayFast.packedGroup 6 0x35240068d33000e0b646b382cb1a86355c16482250d76107416b8cf71fd6107c438863d0db107d603c8d49001a34cc00382d91ace09fc6b282c917aa2f4c1658d431aae089435d841d05ae33dc7f5841f10e2194c36c400f80a603f2003c0ff00f235240088d4f001a34cc10c81f5023e091c1bb8d3d045e359413f86451fee2054471882f108622b4003837d0026003c0ac88db1a1a350c19583291ad233f433481230c4a33dc35680c300a6359c6ab82ef01e9001e12380791a920034699822f1aca09fc7fb881911ba230c40b88e5107a205447188c9108620bc1bb8d3d01fe001c6b080111a9e0864310861f0566350c1958d690dba0d4c2248fcf1a1a091c1bb8d3d03ea047c07f80791a92003469982190566350c1948cfd024633dc02980c301ea03dc17884ed1ace192c366422f9aae091c07f80111a9e00346998219045e35ac327871106f20ed4686804502b2188a1bcc22f1ad6091c1bb8d3d0cee088c07f80791a92001c6b0801117a60de43b3846f163a2bb449f87830d32359c7cc86d10e3e18ea1bcc0111a9e08bc6b58711001a34cc327824706ee34f414b80ff07fa0a5c33b80111a9e0034699821917a62f541e483e107c60de428488491ac6233c02484c2845f091c1bb8d3d052e19dc07f80791a9200446a7800d1a6608645e98bd5076e1da41fe83c907c20f8c2848d630ca2012411c8619102a003c0ac88e31a1a20bc11788db0e120cac6a142478022353c0068d33072a0e646b582471a7a0ef41e48455052e1da41fe4455801a34cc6ab81f5023e03fc03c8d49000e358410c8d6504fe191420a883f107623744718819105e08d401a80030082236c67b8d4305da030c07a43bd848e34f40088d4f001a34cc1cc8d6b072e34341ca80791a92001c6b08219077a126c1178d6504fe191411a881711ca20f420a422f8cb6126c07f80791a92001c6b0800d1a6619dc14b87690d5208bc3a186fb095e358c2ab846f1ad211cc3288789090a115443b886310c10ef61238d3d0022353c0068d33073235ac31b82970ed20ef468f4637801a34cc6b3864b0022353c1cc8d6b072e343407f80791a9208646b2827f0c6e237440c8847117608d401a800500920dfc6b1861f08ee19842b18fd70d1518de03c8d491aca0034699827f000e358441f841588de0d4a123c0111a9e003469983991ad603fc03c8d49000e358410c83cb04e218dc6b286450cd6105412c88dd1042208c46188e311ca20544228235000a012424d837f1ac6359c3108fd3048d18de0038d6100f2352423780111a9e003469983991ad61da413883cb072e34341ca822f1ac6194420a88dd107e0d4a0fac0791a92001c6b0846f03e90dde03c8d49001a34cc13880111a9e001c6b083cb01fe08647fb881511c62084421825700160dda311c23906fa186e3fe88148c3319dc0088d4f001a34cc10c8bd317aa0f241f083e306ee14244248d63119e1944261c81b04710ef60088d4f001a34cc1ca8397080a070468641f581fe01e46a480071ac200446a7800d1a6608640fa8cfd077a34f419b83291ad2350c35882b308af20c4472883d06ad0ef61e5827106a220fc46e83bd082907d603c8d49000e35840088d4f001a34cc10c81f51a7a0f2c138806706a23f8c12b422f8cc21b7a0fac0ff00f235240038d610022353c0068d3309860e5c686822f1076238c417885f14f6350c1958d690f12115c0fa8d1f0a37070410844c381fe01e46a480071ac200446a7800d1a66130c6b4832b1a8602e446d883111ca20f411744c384321e241ab883f107623744718819108e23242098239000a0df4310861f0db9104e30a86170db908be03c83571a9103fe0038d610022353c2048d4301fe0ca403c822f029e35240068d3319ee0b5c67e8123082609bc13f8d650cee130c6b3864b0082355c20382190a360d5c41f88dd10323fec11c451b800e358403c846f1a91142632b8cb50d51130e6b080111a9e10246a182251aae101c5ea86bb05de1074163802104da0f8410689ab088626fa209c0791a92001c6b080111a9e10246a180ff065233f41178cf702460034699804105ae053c6ab8219082608d432586451ace35941778297135d104e03c8d49000e35840088d4f0812350c07f832919fa08bc67b8123001a34cc1b8c2d705cb205c472883d06a908be0038d610022353c2048d431aae101c176843881ff001c6b080111a9e10246a182251aae101c03c8d49001a34cc10c8d3d079609c407f8cfd066235a433782591042238c4608815045e33dc7f5815b1ace1aac32582d9082508be0068d3304e200446a7821905ae01047fb8235072a0e5c1cc863d0ca2191468684c31ad503fe03c8d49001a34cc69e82710022353c0038d610796355c2048d43080e086408080670686095c35e88211046238c47288150f6a03fc7fb837102b633dc02080b5046a186c00a415b844a030c17682c681ff08940068d3305ae2bcc0618cf680f3001c6b080111a9e0034699821902b635ac1cc864f0e2203fc20384091a86355c18b8313063233f469e8d6900ce0f2c337825f1042208c47188e5102a21141bd800502b208e468683b500f103fe0088d4f02b635ac388800d1a66193c1cc821905ca350c07f8d3d063e0c741178d6919fa02e415c883311ba206442388b106fa001400982390c4a)) (q (ReplayFast.packedGroup 6 0x7e2819c5a90c27181430945658b6217fc2b25031832e081a7b9c60b1ee522c611388b09fe3011c7f84fa5843a3e927c1c60f1f053e061138f8084a30884128424f8442093a249c4770925126623b84988e3f154c38f441d844a10720b1c55502c5092e110824a849b0884126424984420922136c22304d915b62a7856c8acf153c2b3456b8a9e15aa275c47b09d5125623b8494892f11dc24b45318c1a14c2256c47909590b1e11282c68a671834299452f8c1a14ba29ac60d0a6914de30685368f37183c3cd47938c1e1e4a3cbc60f0f2d34ce0068d328723089c1c84393844e0e4a1c7c227071d0e2e113838a871b089c1c64f6b844e3daa105c6110415081630882049eef18447bb42078c22081a104c61104111e5630787948f33183c3cc4d6988b635a2474c75311d13fae1128fea819b08940664f7b8c223dea106c6110419199e33381ae912b183c44a43dd8e9a1a843b7860f0a9e1cdc399872d07f61b943cc879307ba23c4817c4a50b3540b60fb85c70a4d40ae390876e830f008c0c3502983220dde2d486050366271c1bb49ab8a8a14fc58089ab1605409e350876ea04b012c0534af983220f4a448c79f1615204e583901d07ee2bb41f88af50c0a224453a881315f21e7c58590238e9a4002409c1d30eea11344094d6390b22032448c79f1616202e3a688488987131c2cd41f5901623cc6b140b1a03a130c5828b070162282435085b703e9199e0c88af483eb05a42ce854d0bfa1e7c585860f0e9a1dbc39086210abe06444488af511be07d4401902115f102c680e8b05160e16743cf8b0b0c1e1d341fb866715da407c0e981d914ea02c457c50218bfa22b2261c4c31609223e44788eb0fee06aa808c729203d130e57f8b0709861174041901d02d217f43cf8b0b0e9a40048088af8898728245838aff203a17f43cf8b0b0e9a199c1fb8aed0b3e400426181d915f14006307877d2001199e39483f715d912ee33384baa03f17f4261501d96121ea4583501b90f606aa162c2c50db140661da83faa02f182c0c781f8a02b17dc0b488ac95d70884575501382ca06aa43ec8df10f93ff67fe8470901321ac4045011835621c44564843901623cc1a78842a01f1bd47c24fcd88d63f32423c8dd108d40366b3816710061fe40d54cfd99fa26fa805c0dd1b0d402610781970c220d8c0888153040a023c04b81dd03bd401e30786f10f26165408a853481ff184423480fe9f0b18447c2500581de00ca7c2c11b1f0915762a6855ca00703740f7500188c21e527ffc1690c413ff622a88669ff706d43f344c382de130a7fcc16f03d91f0600a889f0f813fde329863a9fd3063c0d74fdb86c6054a7ebc16503d93dc630584531ee13f5630781f499fb2c0407d80dd0a92361a44ac5430a922c0c67e8b00911322a444a47eb8ff21faa0dac8f3111106ae0da857303553f4e3b788e909353f363078fcc8b8317242e081ec8d0b15cc2b883d28acb153c2b2413581ba14f409a42478a9e091a2d5c6850b56020424f8541097d3f3637987969def1d3c348876e9da3166c3b786a10959351e6a38ef704e63b427e3c63500653f1608882169a1b168c6864fc19e1213e46cb4fa982d207b22b4c54f0ad13e862fe816715de3e5643881ae9ad705fc0bc80329ad318440d181e10419359e0ec8aee9ac71ffc0f74d618bee05a40c786208f7318443dc4d4f8bfa16bc391882e9a93025c047803290b323ac42c485391e6214a37bc6f71a85226624f857d91e622642be4d438ea61d5c31d486990d621a2445c8d3111534f603f81b29a1b05a40d74cfd8de2128c270852e99ef0db42134cb58c22118c7bb456982fa15a2579cf9915e52f4e2a985e895e71164214842b070e1f52577c16703d92bae32c824a955316942a5861290ab237c42a4aa7835e271e45287f991be1fe24dec7290c4126be3a7874b0c7526ae27086f10a5d206640c880a91e31dec3bc863a91d3154c3bc871e91b7153c7e248cb8a9e17fc2b448c78a9e15a22b2c4890ac922ee2a78564916305741c548ad83b207b243dc1ed10e311543fb43bd83a6063c1de81f890c33dfc0d7485f831e1af2058c77d08c61e52057c0af002e02c2424c60f0de611ac3cc449b8d32126a422c80b11e6210e432847090631d3439ac60f0de61e4a22ec45d15511cbe39787350c7520be0b484c38a9a130a413c6550e81204e7b8836d1026109c454885c904b0db479f46e58dca2086375863a903323cc45046218b461534310480191e623c23edc6a10e191f56162863a8f73116c0d18f7688bb1eb455341f588ba07d23dac1db0eea182c0c9836d089a102c42c88eb101a07e238cc4a309ad1b7e47588e88d7b182c22181db03f1199e44788eb10f518de46f88908c470edc21e46218abe06bc30cc88f11d61fda261c55f1122237c40181ec89371d3430786910c761dec372879288ab23ac4004433901623cc432441f83a63de41dec1ed06f3202c47987fe86ef16a43094235809208d2123c5ff0912159a117c67f0cfa166a0fac77d01ff1d643ca40798c821d7c3444011844619fc21940078022353c0068d3304322f4c5ea80791a9203fc00382c905960b6416b8d431ace33dc6ab82250d763fac061841d083e21c40078d0d008a0e5c0ac81f5045e08dc40a88e310860df43888fe91ad508be5ea8bd300f2) (ReplayFast.packedGroup 6 0x197c1818250a13706440d7509988fe15724dec5f51379425e74183991c6d425615d842a91130b0431d484f9112213a849cfd1107942460ec908f8bfa07ba846c6f30f31422e0b381ae8317201c42e41858316006c0c250898b6e421e35084ce937b06444de508593563dfc7b8508390ee0052840c05501e941fe08d8536a0fb1bd4299507b80da409283cc6f31f0541de0408136a0eb17ac30950738de214ba838c47f1ea541be4788792a0db0154128506b8d6a18ea312c62510ea120a1eec10307ba14a2834c07d2051419e43b881ea0cb197424b4f7183a63dc2831c1d303f14186256859aa0bf1dd42e5505d8e5205bc7134a098ffe3e740da8a0903ed416e319873aa0b31c5439d5057817e03d282ac77d0f35414e251852ea0a3074c0f6504f89ba172a826c74b0e3d412e2f285169027198424c40b1902602c2824c49f0a49043e0878032a08f126432e8516a08b0834821c117023200ca51fc8190c25204e4098a3ea0831d343c9503f8cca24ca453c88b114d2c1e583855ea07b1574583c68f15eb228c3094a098af2149a333c44d03b640d21eec5c703ed02c65838af5141228fc58385a901622bbc45287f90cce0f7451f49bf88d2081a360c057092d02c605886c1137d40ee43e84bca07317d40b587290abd40b62f18518a03b01a4054501388c62c163be87949607222c4084b0183d6171c27f4aff80a603d2576cf6d01f12aa627386e70a5d29d63678510926b07841064895809a02a2448c47d0a291f2633089328d83152c57f88951121140e0c881b28983127c29341a589c617a20cfc1a5033d06b60c781d303ed02c680e80b1126a2c1c50485ef15da140c03d80a515fe14fc2a28b03160213845548a3f0b521304080811314ea063c0e981ad1efe07da281c0b1126a0da43518a0902aa054c06881010a062c0c360811315fe29d42a2818f160228fc3e481d303d60de40fb4aed960e17bc2818b03126a02c435186c115fe151458084e10422044c2604aa9947e1f260b48b050bfe2aa2360c0a50b6e1c62281ca090b5224d4058853f0a762bfc58080a50a062bb423e8b050d82157444b87c90ccd1b0605880a515da1b0225dc5f308fe12ec2ae4fe7833a00ca7f2c5e50a6d3f3e06780329f7f198424b4fab8d8a1e123a1c4e10a5d1cf63a1862b0e791b065828a0902d228fa1accd310d820d627cbc5c70a4d34de3228d309a6b06740b14cfd8f82189230dc61b06f52c2e30c81ac926b2c1c49a8af496130174332825095eb1ea4584452589ba1492577c5f12065199e0588a0907de199a49aca09160e16a449a4aa795de22ea49aca09016224d45534aef80b6125a553ca3f14122bbc8198aa707bb02c4504816707b92bbe2f88b0695db12242814aa98b6605940b38aef118d26ae0c88d0c926b06441f78af4926317dc81988a50d4f1fe468645038d4e134a25fc6c50e090f761fa8aec816328fc80e80b10b660f744df84bf0a062c1c2a58cfd0a862bfc2448b030d4224be25184ce8a07140c25fc21707bb117450483dd15fe020c51f85fd016240742d98b07097e14fc2a28b03160217fc270892f0a2634dc2b380d10fee059422a81f2925f28fc0588b0707ba2bfc25f853f16061514580860d125e24c4247879f161626ac80384a911e112fe25f8503947e02c4583845d14120f7457f80830bfa153c80e85b3189a347c8148af50ea224d4056804d00a234d46f544bf87ba2bfc25f8b07042214fc2a28b031602044c27084c18a661bc444844bf94120f7457f85ad08ba020c51f85fd01624074554813f02962c1c81988a510fa1fe42818683097e130424e849f08fa2c0c69b85d10a61140e57f85ad010616cc386870b0d6a140c69b85ff0db2196c809856a9a6f16cc80985668a072bfc23e80510cba12f424b849d093e140c2988b029a6b059c2b58aef8e6e2bb2554c083160e1e7c58590230872355a49bc04d00a2159a49ac1a511e701bc2cd48eb891e22ea472c5d311750f765838a3f016240742d9892f12621e7c1ee8b0a91c7196c32e876f0b2a133a0cfc19f0065237e2398faa91bb181c81643bd8c160ef2417c5f7105d234e3088f9691a317f457741e78cd2079a467c2d5126d23263028aa8846b194411a47b784361eda1d5c649075522fe13b8d349167087c7e748a984f634da44fc21d1f7d21ae10e8fe68f17086449a41fb8c1607ea12bc21b04ad0dfe10f837e86f7087c1bd437d843e0df212dc21b04b5097e10d825e84b3086c12c42b5843a0ad2158c21d05610ade10e82b68567087415942b9843a0ae2241c473090512162398484890f11cc2434233843208ca11cc2190471149e30385268abf15342af455b8a9a156a0ffc60b03fd07de30581f683fb182c0fe46098c121e2a295c6070a55149630385248a53181c2944237843208da118c219046121464358850900f22a440347cd91ba1f3244ec8e51fc921be472886e902f239440b488791a6221a416c8d31059213646f884c8f8b23ac3e2488591d622122e5c8f30b95215e479885690c7218c468489b90c622fa43bc86310ed1f8e44f87e28f9f227c3e747ef919e1fba26fc8e309bd1ec647187b09103238c46447df91c61f7a312c8b30c49172e44d85ca8f8b22742e544df9102137a00ac7c500291ef63de8014a06f19ac12ec21b04b940d60c981f98c16)))) (q (q (q (ReplayFast.packedGroup 6 0x327a5dec64f0c8a194431e803500760114665850d092e2ef411f8ceb22022f6a5decbbd099630aa5fbc219059220fc41d8faf1f8608d41188233000600ec022863d0c2e1914327864b17be0bc415a8c97183a32ac286856321512f7e6168ce895bf08c4119864f17fe19145fc865117ee00ec0228bb915be2f7a847c0670f9941d61af8cb099df33bc65f8335067231e43dd8c0899df1ac47d282b5181200241998ce18f9a31e255fc44d157d095e12c82570cde019c65f833118112afe2208a9e940b08641648235046208cc01d80450c8a193c3258a05185a0bf45fb8bb917be2b7c5ff4a6b957629ac2258abe985b2f646168cef19c22b7e2b1910695a31f3463e4a0599d20bf45fc49bb8c1e184423789ba8f9b19bc12d45a78b4e0ba456d45a785d2184456f82e917c628140d48c5f05920d746309075023e1abc1aa883f10761f347e182b50006002405c80850b4e300a567cad515a214ec567507585d22f8c637830518cd2ede2368c6895d302fc08e4ae38c222b7e1098c3095b718441088c30940b0ba45f182ed18cd26ee6188c6908da20661f482108b4f04e45e143818c1a184433786dd119a220445a883b04b60d540308067023e047460142e987020b9c1748bf089df183456e853d15b10ec630881c704210e061d98bf1224208ec889838107621e7c27744f78bb6176489944ef8c1a183c56f89bb01e204ec56d853b181d0ec61c091130606448411d86030c1e18445738a6f137203c409d8ad9147a30445db8c0f09de13dc0e983b1156e114c81a880d0ee61f121d8c60f10322b9a1c0d113047644c41c081db076211440fd880d08aa1e7c2d348198f3a0fac57245a7a11e28f21d8c1db0c1a183c5738adf0a86206455c83b111423e740fd844315990ec63078ae70762169c1f58ae89033183c57386671f3a228440c85a70b522ba41fb8a049033183c573860d15be150c1d8c5ef0c250ebe2ce907487030bfc11d860d0bb6176430785cd0b0244dc5738adf157e150c216842b07020ebc1d8843f1572231c0c9881915c544de17f823b0bb617643cf8abd226b0e942165133870210b240cc59d20ea20640fe5131847644d2889d1210476444c0a29131226644d63088a6f0c1e1e7c53851338c1a183c0818adf0f3e2b72898c60f225d444e8899120a25f26ec3cf89b8a227184410982ff0606091412185cd0b02047c07883bb0772231c4998cd1179e333466b8ccb184a018c2799112a25b096c895c68b2253226c415512780d204724d9c60d137226d429d89b2a24b184410851238b1e16442c9858117d62ff41918bf2a2432f8417f8c46a2331ac41ca82c90c22446405b811f056a084c4198faf223e0ecc618511f808208c22bdcfb705690f3e308811f042631521e6c3cf0af60f3288ec5b70b7602b288dc669222d446605b9092a22f19148629115808234c2849c6b106aa424c15a4fe380ce3f8a3e1c3550f86038a7f1c66b0c2b0d547f1825a894f18542535113807212d47f880870fa321dc3e85111816e0ad2887c775089a17f40e99035101a115442c86df03de103416a8784a21b1c5c1c750df809604e486f510b8dda12a429751098bfe1384369848f0a21441e265865700a21262716c597098e073a69bc2c91c2a38847168301060a37ec6bb804104fe34da882c6530cb61dba881cd9b1d9e0b7479c510180a2195c2658496a1ff051428950fd85d6438a75dc393078d34e600e8d2b805603d2694cd2b04fe09e41418d289a5734ac14082751a7134ae75d8d2aa1f73c9477182cb1e6d43e67718da505ae3cda72acd211caa09cc71f50f7809a02b2742ce351c9609d474250f583860612879cee105a2368a875d0f321d636641698d90a1d70b5487550f39b4e3b941688f26a1e309d413c8ecea1df197c1264d75808a01240208d74960f167458350ed8cc6092a875c2dd1d9143a63fb845503d12bd622a8af4a1cf0b4c6f64ebb84f63aea872c29d04913e562d48f94a1c7197c12541f380a606220f4c1e90b8607ca294c5290b7f16fc30950e18f2e1e643ab88f0a1bf02fc07b5083a106121286ec22304420ab286dc0590ad9436602c805d0acd435e377870a835f16bc0d750d39176434c46350d5871a1c7438d8794a1a7016c0c050d18de61e643cb85850eae174c2b388c70cc223c2274c4e90065179629a85330b2e179410642478b62091a867c6530559077e85e820b041206840ef50cd9a861e62865c109021a00ca864c099012200ca84ec0552139431e2ca906e8def1e5437b8796a14b152c85250c58d16430e44d881ea183078410447e190de1f8285fce831bca0e5c71b50bd83ba06741034d3583ba34d285dc68b010e1f3c45e4f9582ce17c47ca8d66a173012c07b462182d6188285bc2bb084927e60b589f89fcf06847f3484f82d2168c0e9884e946306440c78a30a16b044410548998c0e2262859c6f30e093ffe2fb81911ffd26f60b589bc90c313ac2f446218bea1882427c19310c240d21cfc55f109e0e7a856d0ad216a42cc78d50b585960b5c6cc50b385a2366a856cecf215a3b22858c2cb05b23c9a857c2d31e7142b61668d90830f005c0c350ab8cc60942851c5a7214542a602d8932a14f04540a950a580fe0dda851c5a10b5e28a2850c6750ce6166a84fc5eb0abd28ae51585a91761425e84b8e98a13b) (ReplayFast.packedGroup 6 0x38c276836513663132119c2c91946301c05a812101c613e464d40bb84ae00241ca82c90006447c40a8fc3138202ec17d831d046631dc19287cd194d08ce16480b7064a0ad435786b119d902ee12b8009072a0b24001911f102e20f411480d106160b9405d823285cb0e5488f881d0f9e3eec020860d0c22322c50280b70b4e30f410881a907e6023465c85450a722b7212bc009072a0b24001911f103a1f3c40a87df1382010421882e105ca095c65f87cd18f229ec1948c0894f718440318121010a06a41088c3c8f9b01943e6425784ae0cbc65942578c1e0cc41958c0918f202d40318121020a095c2298447082b11345b142e580120e541648003223e04b41724009872a0b24001911f102e20f43068611001229ec20a80b317420d5253dc2e5092b184408f82131781105600180d104521054362839505922b7c53d830b00120af424a4bb98c22047c0918213180112561ca911f103a3eec020860d0c2212540718ba1823e048c1099127180112561128395223e205c41e85cd0b0213b427c84fb19be11dc880805119c62e842578495092e19844638d6b06aa01a40918c0e9743446c88b8ce50cd60cac6404009800601041ca82c9223e20747dd841515be29ec40a89c1191600242d384f91971169e30885a701c5002600480b518120cc41948ce1197d29ee1708bc914f630e256fc2c9223e20547e18ad18d5e444220ac3cf082a32f45ec8c5314f718440a58212882b000c1e78415016e0e54164911f103a3eec020858f0b22164c308858105f62f2c50280e309da30f41088213012e028c65c84f520ca2fd2502c6110b4f047c1098c3c882b105417782fb1915105665e82e119450f3e1ca82c90006447c40b883d0c2202ec11982e5023e0ba61098c5285cb205c41e82c906a908ce16482ef140902ee1ca82c90006447c40b883d01761054164911f102e20f45de40bb800602dc1ca82c9223e205c41e88151f862704218860f0c2211b41e49119056a187412c8355023e0f3c10983351869000e16483950b4e02ec56882e505f20c141768233102a27047e182e914f6000c5ec8ca319b613bc60887bb1f4a321419a8cec94f7322c6778cb280070b241828233102e20f440f8fad102a3f0c1768a050d5e0ad405c80b30c960d54366811f09da03dc00b804b00062eea502c61114f50ba61ca8233102e20f430882e9140a29ee1aa811f042630e2502c395046620547e18a0509de2f6428e83a3179928165028c110a3a0e8c6054233843208d41188233008a19143278ba0940b2f5453d86af08120e8c66242e9979632f464584ef0c961abc60482331f6e2f52172c2c9177228145f58adf102e20f417440038c1a18440598003023a08c408f82e4940b0b24306861105c2281417d8be9102a2fec7e186af17aa2f740348141056a02cc08e4bd581720ad25cbc3470592163c2c885930b022f6a568c0bb0b4e0b241ca858f0b22164c2c0803b046220547e18ad1172e2fac1708be917aa2f6e5f991231f4a0c845ee4bd5972e02ec5688beb05f62fec1708be90b4e0b241ca803b046220547e1851d07462fb25cbcad1072a169c164803b046220547e189c101760be418282ed197a322c6778cb3072a00ec11888151f8614741d18cac95a30e542d382c9007608c440b883d102a270405d8ad105d20c145cb8bbd06aa1834308811f024e084c60080bf06720ccc08e8c55186a01843e64bbd8c220d5408f821318912e5e1ca803b0462205c41e88151f862e5c308811f0426314c61c851d074631025cbc46f06a10ba616483550c220ba2568c2c90c220bb41aa82e9823e084c5f040bb8b4e41d405d8395059200ec1188817107a0ba2336c4b90d150ba616483550266333205dc0bb20ea0d1c2d382e9072a19b4184830705922b4466944ef8c1a18442774ad195a21bec6674ad1979e18343088ad109df02fc2774ad18c8a08cc40b883d06aa047c5cb466d8176169c16483950cda0bc45fe86fb17f21914119881513822b441958be495a319ac12d806706622f72336d0750b4e0b241ca8ad1102e20f43364ad18466192c668466d85922b4205dc3950b4e41d45f88bf7059202ec3368ad1983a18445e78ad1188d2e863258bde972f18445cb812b15a230025cbc611189a2b460e382148cdb0e5416480c317ee30741ca803b046220544e0860d0c220d540938c0d023a0ca40308ad081770e542d3907517e22fdc1a382e905920c245de8815103a27047e1888110ea2f6c05d860d0c220d5408f81270266303c05f811d00c201cc3e68c808c071ac415a40bb8592332c02486510d8a2fdc30184af185a02ea301c2c90c06120c16486030c1a0d5408f866d0a82152c36b8ba08cdb1834308866c8c0718343088355023e180c336cc9b17aa1ac47d282b5181e02cc89346038c1a152429e8547172d13be09c91268177332c2578485090615342f984ed192e1ac47d282b3056a02f405d86030b1e16041aa866d09de133a336c501110606d42e587770dc21b74336852689df152435284ee992f2f2464f8c9b06aa152415584ee97b72ef41ca80570a1a197424b84af185a2f6a5dec39504622ef41194bdb8cba015c286849717b61ac440a8fc3056a02cc07b8c1d823e0d525edcc1d17b530b63228669218a08ca615c6690d15307664d8bff82660d525edcbc90996)) (q (ReplayFast.packedGroup 6 0xdf41e4840708d9164e380876e89ef13ec586400386be000a1e5cbcf04fa319a1d8c79f12290e0e33d826c85c309bc618827104fe30d456f8c4e857f1e7c5c5400380060b84623425788da3122001c38304ae183c3088003079632ca001c38304ae000c13785d90b22183c30883b1044644941f481c708da26ec5e8867704fa09b4634802700e609141d283bb0e3e18ec15f86e906810ec61c182570c1e18441d883cb879611b21d8c00318fe09dc1d88bd0875325dc1d3c79f12dd0e0e2ec82e10bb60aec2168383044e10ac27b800304de0ea41d283a7060e0c2440c8593150630f430d8adb978209f4618461b89de186a541c26f05ca2a0c56d8c6117960a0465d4adb95b609f413f8bd69507012c03680a704da03a47e345938bb6176417082bb085610b41d483a5074e0c1c184881909ee000c13785930b02073c2778cb10c36333c13f8c668c371bec30d833f11eb19dc13648198b9a160446382e1000609bc308912507ee071c65888f5066a1b5436b821301da1c2c499858f0b0219dc26886a88c3701b4034833e8b4f183c228c7ab0f5a1e845da425785c2176c2ec843f212a0bb412b82e188620b841af85a70c360bb430785cd0b020ed41db83eb07d2231c40c845114b62d8c5c48a21171e07646a748198c2228cc54c881913f511462288a4d16ba285440cc1691829186e1e582ec8b4f0bb4308881908de30f22bdc10318010bb630786110b4e0bb40828415882a2a7a176c5a70c1e18445428b4f05d3114459e42e188620e543078611150611b41e482ed05c20bcc17c82fb06ba0c8418d82e90c362b8c325857b076e32aa30dc6110426186c61842e98c220ba230dc64f0c22084c61c857b85921abc30d8041016e15ec11c461b868e2e5c8918be517ba20cc3378067116a097a176ca830c362ee45f58305197a1e0c30d8beb05da322c1828cbd0766318400182c9072a2edc6608333066a0f0c6048cbf18422eee5e18fa497732a0c1d984310c22183c236800317762ef45dc4bc390663ebc3c54bbd800609c430d84310c22183c23683db17ca1e0c1828c8497772a0c30d83b317c60c14637878315060ecc21886110c1e11b45dc80028c370ecc21886110c1e11b4001861b17730f6c5db461b876610c4308860f08da0f241648395076a0e8c1ed83e904222ee46308c21195a0104327861a9773000c1648395186201043278271047231ec60c88150e2205643fe837a976f0edc6398cc104e2321a467c649119d2e86388815906f52a0e54183b318d12a0e001826f05920e541da83a3076e309c6618cdd008a1c440ac864f047220547e187fd06f60f245418cb304fe09c413e8cd918fe2f4456fc67715a301b41364a838592163c2c885930b020b8417c82fb19262fcc5688cda94f71abc15a461b8e22056430d823894e3449461e4a6b8702311a502cc35186209cc5e049bb97a20a0c66c49b391ea31e45e5827318c123d647a827104ee2f0a47acbc504fa316a420c9dd0f3e276241fc6ad0d990f3e2908f7c86a3319c658827118f90b96172835118b609fc641435184f209c463642e598c232ec13a8c78829b018c043408591ea1822002c83f1f5e447a001c00500060344042814d06a20d6c18382e505760f9c2d34351800a176c2ec8351087e42540044351810a0b241ca82e506ba0e046248c3106420c5418d8c0118721eec61a42e585ca0214002800301a2183c308830705760f3c1ea846c829b0534042800500060344164839506b60c1c15e83510fbf184424ac3f304210d463068611186230f488f8817107a0d4408f812d1772449c24a42e585ca0534172860f0fbe2e341fa879d17151f7e172860f0f3e0fd43d48b8e86a72a7c3cf8a9a85cb00142ed85d906a60b942148cc70b4f18442d38727889611242228a828b4f183c30885a71686110c54545a78c1e1844220844715250f3e0028cc686a70d4c1e5c61110310e06308821285cb176c2ec860f0c220b942364353800a311a042c0050bb6176404283a505cb0aec21642598422311a042c005010a095e3088819188d021611d8009000a183c308846d198d0026307861114d6183c308800914da114456640098c1e1844004400587660012004c443088a29c2002c0050012000c0428c6104ae31a419c832d18e2446462f4257801210c40428c61137610c40048005010a3184001814d04ae317c88c8c71066e0f9c62d83a318c610241e58b3c84af0b2430882ef057a0ca41988c6f18b631c4356866f06a60e0441f88b504b20416229844f1519001600483b3000a0216618861106ba084a002c00300120ecc60180b508620b241ca860f0c2231840428bb90002001401f8c1713760f0c1d6835118e6318c41f883b0e22211c3ef837b06fa04141e4844d176d08ce30787a115cd053630780bb959a1e7c5644085810a00242188003059218446018c61178602d45dc89bb06a220f43938c310422084c05180a118d62b04564854501c50216004843100060b2405d8121010a1f3c42083b318c226ec1a840bb80120ecc601408580f6002400180d10c1e18440318121010a06a4108814d186208ec89740098006034416483950452010488f881d0f9e002412b80bb04660c2c36283cf14f63022119c0bb04ae00241ca82c90006447c40e8fbb0082184417d8233016e0d9c1098c010242) (ReplayFast.packedGroup 6 0x24ca65cc2d31cc132ce1968139060d32c63328498995b218c4154cab8ace3efc4634ca782023f6a63bc35d18ed328e7eb88c6993f089c11183e49527112c54946bd9f3a1af264dc1150dea14d264bc1652041324e36b8367062112f624f8539097932461a08c8b80e609b2643c367016132162e98734990716542c28c038d4a300a640c0d100f6055263fcd63081931ee034803298f310340808253055e0cfa63bc2bb060d31ce823851298e301340c14c6f8bf6037c0f74c6d81c63ef4366456d8e72123e247856c98d3036c0f74c63886242da630c539209122560c3889498bf12242694c5b8d8e0c2a62ad03b1149313e39e85e30ba64164247865b0a2129e63798a789893159c7ef88c69413040c26e8a0903dd311e15d830a985b074c0c785af1f41309e296859a962f110c2238b1685d3114c174426188b209841b08342984b1b1438444938cba124a610c53d1f1d15de7cc85e88aeb040c26e85f90c16076c221877503f615d440685770f8930767a984fb1b4530662c58792982f118483c4c118eb2119c84645758c1615d253cc7590f2515d626e81030a7a29e40fb85750f8a2032383c6a50e0d303e26e808a9817112c2238b5498131f3c0434c0790ea1212601c0a509ad149626e81b50b9615d42924c018de214ca5fec05517d12fee313905a940308bc136499d940202044ce47eb80ba40fa09bc7eb026d2fe61dc8bf780b2093a5fac059021d0e460ae839097e71aec1634bf18cbe093a5f6c069014d2c3633182f516192fae3ac879897ab182c5ea410f8cbe0942085c10b021d2fa6331824e97cb1bd45f1c1150a652f8615d833c968719948364b1183ee040429b4b0380da02aa549c44708862d0a393c727088a2a4a53cc4dd020607dc5818526938b29e4588810313892f7e34a869d11e12f763928723164d03b623c85510b3503a607480ed00652f6e31486310d512f660ca816297af0d8c85345f39c3a3d242ac8f50888b110c222408d80d2012c055408b8a9a17cc3e24001811600040464bd583b6417a04ac199012a073a5e8c45f21812f3e22f8f76979b068c232820a951717cc84c4445888211145454bcb84f23f8a310c7290c412f262fd9002960f064484544bb8b3e12ea471c65311c5041622481048bd717ac5834bc58b0638b25e1c2cb215d28ae8518a2a8a0716bc28144df8be2414223ac47509bd29d63078a7493670a444d94bbd809e43924dfc1a3137d2ee62d19038846b086411a43ab80860eaa274c59d0bd640f2255c5350a6612ac2744bb78eae1d4c47886e50f2d2e5e3d687a912e529d62a884790b761d342cd4983853a093245fcd2914ea22fc761827d1a7d1dae8798f228ecb154423c876b0eca166a4bdc22921d5108621085e8905f1d64417497992f214ec2a2897a92f3260c29f897895fb11dc23c80a30b72134256dc53920e12b0623d847920e529d66948d4b1daa09cc77c4a7388ee11e48444a71853e2cf2535c1d9092928162d98566915316ec2a884790ea220be0cd859a90332bbc7c88d668fbf0db4741461582de17dc20f45c19bc60e646ed458f88aa1b7c2e087848b031b6c3418704892b168c41744299962206464843cb879632c2170c017004203e212cc2e10012000c05884291506185412c8a6b188e05141e542598c2209641098c4684b3002424a8ac90c1a2b143078acd0b1e1604666853f1582096405184d70f461a84565461585c232c22ebc0570cba3fca2d3c54716e112563ef8c46885318442148495188d10b637786e90c7510a62c080031f6617341dc8567077600243088c4704220fdc2148c2519ae156466544298c1e2e245c287a3170d0966308825885c30d8c53542578d8618ea119c0670c29086e10d88a8801300241fa85a6801308cc53882e104ae000c0048147029210b2004c23314e20b8400482570006175c2e68429070203ec61a8a051862012c13a80f5189e008438080ab09961442214c5db0bb20ecc1d28428885b30d45e08a0504f62cf4627442988520c542164a7185c200242ed85d906360c4c21583a3085d26ce0a3907a85cb01b405342e18466169c1fb8a710b4e0fac1fb82e5136644941708ada936700242ed85d907660e94214832708590b9612b82e5009601544d9823285cb095c00185a704660b9459e89b30ed20fdc12b80030bb216442e685810d321a8434880af028a311c1da83a3118e1c7c24c85d70b9a02b40108025004e03f453a863a85cb16442c0876f07760b9240cc2cb18cd0026308860f10320022176c05521dd00260048afd04ae000c3088cc714e60bb41a48cb107d2311c0a4821480132bf466382ed07ce002259ec659161b01541264afd800610e240cc81908d929ce307861114e629e42218afc94e7112c2228a7295c70bb46634adf8e220df2541cbf115be319a12bca8304ad2b7e16b8cb09507184410883f70b4d08ce3d6823281430284108461b8cb20a94027824c85330a6456f4593910222da12bcbe10c3616442c08257188e0ecc1db8c3105ba314c2c985a684af095c623481987d6169a12bc3950c1e18441d983b507460edc6188c1518823164020864f0472056438888150ffa0dec1be83c9080e110412b461b97c20e543078611187a11bc6238c4907660ed41d183b7186230546208c5900820b5c327823902b21c4440a87fd06f6))) (q (q (ReplayFast.packedGroup 6 0x396c16e878c80872bb402181231b7e1e0c6e0423385561d9c06c83df01ae100c0e181c707fa0e541d983b7074619cc08f80a306c62f6c3548f8f067e18f4329841102b6010e6b88aed002a08cc7228d8f06e20b5c13880431cad0dc63e18371046d08ce6c28e3b1b7a3a9472882d70cde09c411940159ae21e0c7208e871d4637b472b8dbf1b160564033801495db3a043c18e7c8b4f169c4ec441d804200640554219882208942cc865305de1aec163841d005a08146a1846c81af0f7c06c87670ce60aac06b86530e020cfc11286bb08060ff40e181c715da086431d897b172e24aa576c2eb0c3525ee71b88739ce609c472647b78f6e37dc774839b1db11ede3db8e1b0732389a3dbc39d072e3d121e3c0210032029a06bc3df0ece0aac20180d707be03643b386730556070c3db8bdb0d5218ac32c86550eb611841fe83c70726008c014801b01560d8c18882c7067d1ede26581c70386035c1ef80d90ece0aac1fe83950e120c541af861b1ae238dc4bd8e611b72393474a878d8c9608e440a8fc30d5e1eda06bc0d70e111c4e7998edf04e23c0a06bc3df0ece0aac06b840307fa070c1af8147009619cc30d82190eb611843c6871310e602ac35480230caa3aea439c2191a56338c01680f48e2716442c586c30ba2138c57642198e261c6c1e340d987c60a6206bc14701ab012c65b4015873a156410c864d08e6035c11c80d5002a1ef443b87ef1fe2037c0b940d581aa0364439817281af15642398815103620743d887ef10ea05cc06b8ff09faf05640b84fc78e220dea7dfc64f073a011411b4fbd81723e9408387e3106d3e5e2f3820c9f1f195c3544d3d8b5a34f27bbc5ed0a9240ca78cc6f50e11223e0b5888f17713c560b8887390e6121a015c02b003a03e23e8c72919d1000632184b700021f442414ec5809e372632c824e9b8742842da873e97ef15542a7818883ff076c0c9844d03fd2bd62fc80dd15ea42421e2c3c517ed19b631f866b0cd936be321821b090621bc4114d3f854e071c0534c6d9eee34fa626c0810a8e00322b4c5b50ad11afe35f82c69897312c62685e8962304446b447d78bea2c4239dc741140a1cea1d5c64918da0aac021804f0cb23c4412783b307723c5478640438556192427d80430fae1ab436688c3118a3ebc7da8fbb0756038c0738557016a370c11c839502de43d46d747d78c9213ec0218dc90fae3b147da83950756120c39484af056e3c62762c7d70fba3ebc7d682390d9a1ab47624f158c9213ec0218f15118623147da8fbb1fe2038c05a8dae9e2b1b343568f0a9e230eec5f44f0f876609226e5c27f222937267888dcb008613ec05a80e298db3c546e48f0f0d5a02d402184fb18d9364e033825a9aeb01b414580ac8f8738cc3e18e409ae335d47c78d71008e364a7c7c03f008637e27bbcf7722060b5c6d34f7785ba0b646cd4d3f9dca34fc88147c39b6238ec6bc80b505b613ec3e14f139c8a376c2ac8e3a9df30d7c216870497f7059c1de48df9ff604d244ec54f0aa61d021aec11106ba08340a78f7b034203a23e5c6f519c10b9e2a185790a5207f645081fc856f1da432a8bfb0d510ace35882b281a7006c00b838f0c6609b2044c39500ba39dc23980551afe013c68c80591bc200d410f839b02b23a04739866301a6397405b808904960b241808e7d0d5e237c7e187b1056e018c03284091b6a39241998e74811301546bf839500b23784739839b1d02198c0698e5d016e017473b804f1a3200d413782a305123be473d8e490f9621b425b864300ca02240b5848481a701646f08159043e017473b80551afe013c68c803505ce092c13782a3051239ec72484b70c8619ac032825b08e6208c414886f113a1f3c24180d3010d3be602e8e7708e6013c68c80591bc200d410f81590f620a240328e4891bf192427d88de838b00dc31f84fb030f12dc241407180e201d42cd81c5030e16cc1ff4ce983b2407a588c1690779222e0c6859716211a7e1f889488d2f1a7c34b88f090231eb43cf8b888b871e7c3d68b7483fb07f40fd85730b850f760da8f9d07b915be1a790768a532044294888b0ade14aa549c7ad19d123ae39985b311d51c9e549872691c716dc4714eef8b3a427a545c59f1515023609c808c812b16e404a4ed19dee3b4246fc04311bd163e2fe858e9dab06447d045bf8b4a152c08185be9d87138c3614e2d8e2e1d026b5c77d208116fe24f85be8af3150c2bc4d658d2e12942674c838b6e1a843b78c8307f5358e369870c9a97118482a4d3f85b636424dbc9b700fe2b4a694c05904a133be32d8740891f42ac247825099db15542a9838e99d71d343b786a307f50b0e16180ce99d31e7c5c74ce58b66232a66bc083205115e60da8f9d020607f40fd85791f2d2bce22c8cd715e5338e34d86930c75338608a853290e71fbc4394cdf84d20cf2299c4e10a6515de2a7860d09c2442c2bb4cdd8922159a66dc4e120f933665ef86d30e09335e134834299a721bc45c43dd82060f742bc852a99a3138482945bf90223e7444588a10b7e149a2bbd1090aed2f4e31d8f9917a5170e2e186128a5320447ce888b114214a2666c1490e19332e1b190b28a6b12a429a4cc78946326a662cd651dde09cc7894cc38db60cfa02dc05b09a1330647486e4997f05a42af4cbd803a00bc0c04cbb8cba) (ReplayFast.packedGroup 6 0x1de18e86770446132c1d5829911ea0c6c189831f002e0084011802700ee0ff404a81df0d523e3c1b1835f211a18f432a84ab0806073c2da815b046638e46898e3b1e2638f43c484b5173508ce022823305a639841d18e5e84671ab436282390162205440f8fc31f5a1b3427680f9046611141598db30f1227120adce431cda349475b8ea51d5a0b4c25a815a87570c741eb8e351b6e0c4c18f83aa899719cc18e86770ed21db4189831f09960a141eb8e351b6e0eae72f8e8905a62eea06ac4c906fa392c06a824f1c5e30cc61a86ff1cb239341d18509080a0ff40cd83d517d6393c3c483ab073a396c32a87171b861aa2284c3a3080a0ff40cd82198b722f142cd415b8c9601140ad821889930df41278509099114762ac840111ae1caa284c5090ce61d6c28e4761850a0f5c71a475b8e02314a339c5550aa6177c2f08c3f07ae0c6c676839306260e8c215451d8eda19dc14283d70e023a1a284c31d0cee1c047208e8718a2314c6df804507ae1e3414c88f50a12348c189831f004601847558ea31cd63acc7d884b50252194405c85211d6a041c3f0840086fb093c6ed8de31bba0f5c1be8672843f035c0218089049e087c6ed8ddd0a3a19ce3808dec8a3b0df41ed8de70c96304c60a86770f1a0c4c18f8ddf1bde0b4c28e88391f5a19cc3b487831be119ce6098c150a1237ac6f484f3107d0df618e8dad053223d467f8313063e01846ef8def05a637ac094837b8a423ef210fc0d700860224127837b0cee0df43b0821f0caa1aa4339809511e919ce3b086770caa1aa437f831d1f360f6c3cc83130eb636c471c8e431c7a1e2429086728eb70e5c3ad8e631cda1e241d583b71cc11d6e1cb878a843f0df43b0831d0cee056410f87bf18ae39146e08c590f1a1424022864b1d4e11cc75784f30eb6349c03184b5090621b43d880b9062639ba3adc29907b60c4c3ad47bf8f060df23c6c58707c20a123c5c7c30d5e0b4c40a8fc30a3a0ad405c8dba8ec31da418d83130f061d6e39f8e451d3e39bc3e18fb70a391cfe1cb839b1c89132e3c18c5886fb132c18e81590caa194c75a8e411b7e0e74388831b06260c7c74e8e6b1d661ac405c840905723f741be44cb863a19dc0ac87011c8236fc1cb84cb0d521bfc7cd8eb31d56148418d908d1d3a1e24339cbaf17061ebc5d644cb863a36fc6298c510cee1da43b68eb5050a0f241ed8fc71d3a1efc189831f106a39ac75986b10172102415c437b81120dec264c7011cad0dee04480d7008639341278e2f072e0dac06a87831cb619541db83fd080a0f240d4819b07ca0dec3e183151c8d0dee1cb804502b2205440d87fd0fde0dec7eb870f0aae1cfa06ac76901a9093e32c8371049e39321b8c2f30766092a127c701062619641af824b1f662cf41d98e8f1d2a39844678d8084673a747318d83119e3a6a044c04301ae3784724823306e2093c1eb80891ce1093e33b86590d5209b404ac0950805022632c80890cee0dc435484af187a30ec1e483e10a12132426684c281130e54044824e899339dc023815909920eec7408fc70c9a1564603884a8993346473c8e77049e092c02a8d7f02aa04bc27a89c909631b5c28a43718cee30f461d875d0ed21db4740828507920f5c1f58e710d8e0e6c0ac87111cee3f1c326855911a908ce7248677187a30ec6f0804301ae38cc02282330ed21db4740864f073a0a141e483d707d639c40ac8fc70ffa205411c82c9087a39ca142c01104da01dc2cd42339bc238cc72486770086035c142826d0466100a142c677187a30ec1e483e107b60f5c2848e751ce239dc1cb82851d02195435484af1cf20dc473e86fb1cfe1e643c483ab076e39ca1efc7a917190eae59d8b2d0f5e2ce21b8c651072e0114279848310da21d43fe881d116608e420382c9099239ca142c65102b20e5c02285591f8e212c3fe8875102a3fc42428239095e1b2c35486531cf908ce04a86a90caa194c576404381ae16142cc876700860f8c06c81cf0805056e40e8559180d010e3b385990b0a035c72487011cae010c0e7815a84330e743c5415b9c9a10141db80d58f06396a021ce491bba1bfc06b86730ece39243808e571cb21ab400a8e4f00863944023815b0c9201ec3a2868306be394c30d84f30f1238bc06a883f08ba2304461828511023ed441686e109063fc4470854109621d844e140d585ba0b4c6bd80d51c8d056e3b38673008639443808e570d06047c0a081471af61bfc1b383ab0c360b74717401586420c8c00a40d785520a5c724409d972e25bc3d589928087132c7c7401584660aac3b380d907be035c20181c3038e0ff41ca83b3076e0e8c0ad84af0996027410c833f0e020dc419f870100860054059ce410f06391200ac04708e60cfc1af8eb90ca200540598eb51d0e39ac72b8eb31b7e1c440ac80670cde1ac405c8cfc81671e34328804705a61abc3e18815103a3f0c43a82b5090602cc27680f88087376c024804284330c5410c8708808736b46ee833f1bbe1c040218dec82b708cc06b83df0ece0aac1fe83a3076e0ecc1ca8403038e070c06c867317b61aa47c7841d0c5618f4329875b08c20054025815b067e0d7c07a47c385a61e2a3c6c7831cdd0dc671d8ea31b7a37a47288e65008a010e169878c802b010c00a8d8e808735c40218315002a3ad47378dc11c8a)) (q (ReplayFast.packedGroup 6 0x304c145811f029a346212ec26f04b90a7614e8d15050e344a14ec291053a38ba1dfc64922550ee61378187001e0b54167801505920ee41df829d1af236c4200c04b028e415a1dfc2c91c6635fc6da804f0ac10ee61648d131a3233c467c805509b10976324868a8087003c16780151c6e39cc14d8042830f19ac25b86492256086a021c6c5002a38dc6198055001e0b3c73986490592092459e8b0d072a3a4c74c80431bca011c1d28e830e22061c257875f0a39061e3af8711008e156432481870e5612dc46c8d1d0fe2051c7eb81a9015d061e02386490312147443a861f117a1a1a021c2c900aa0ee2007ce61030e39943248043002a38c436282c9076634ac12e82a105360a8c68b8bdd1cd2192c5ed800f1871097673783b30c9212bc1248fd90496005c00d8059009e35f4313862b0cb2377c68b84fb1cd215640c4886d13821ff412e8e6f077e09ec723826d07920f5c5d08e5e877f2ab42b28aae801f22e46ef8055001d06260238400830f0054718805d059219940c482508087005471881870536010a007c86f001d010e0c380151c621b1416483bf1cd20a7c59e8042877f005471882c9077e0f6602c83b9877209221dfc3d91a2e005471882c91f66399425b86c51bbe0efc6198d7d09f6071443689c11e1e006c1d990ed049639bc3158559091e09761cd8e5f071e0f241eb8e4700ca19ac13d825c891f2cc459785ff17890efe02a824903130ecc7304187802a38c436282c917ba2f6c02a8e611e1e0b2400a8e310d8a2f745ed80551cc2301c737864707b2345c2478fef077e19643328e691cca33d4007c03d096e12140c3855709da0624014800e891f0b2400a8e310d8a2f745ed80551cc20f6468b8ddf0c9639947e58cb10a160ecc247464b8592005471886c517ba2f6c02a8e61180e39bc323864b19eb21d445e8c3898a319648364c3984de0a241518e471cd219ac25b868a8c9700e416480151c621b145ee8bdb00aa39846038e6f0c8e100425b82a31cd10f6600a8e311cc20a841ec45618272415a1ecc2c9009e3c3a021c3b3186500563628c5105b2192c16982dd187239746be85611a2e012c0a382a7068a010c05580af011a0184037806d038607342cd8e4719fa011400a8cf504ea19ac12d884510461d7440b8237072a0e5c1fe83d91cbd005637f80148087012c72e81470592010c07a434580d606f40534043895e397415381471872314405f83c71b6606f40e181cd008636ec67a40438dfe131c021859b04a6005600a83449b771a0c6db8e4704ea19ac033912c9b6f0c7c3814d8b809635c620e80f49a4b3db407a456185921b1465c82d905a635c46c58cfd0c4634941ce8fbf102a1ff42b083a31cbe2b7c6d6c40708711586362856119712b7e0ac8ade9b170b243628d8b197135c66b88d8b876a10f26b8c28104e6010c73444d9817e1362695c2c921da198c8368d2b05362f72695c29b17b530ce6198d809a4b39bc1698eb498a330dc1698c5099fb439c6ef4cf59cd20b4c7584cb999723a52662c66b1089260e0278982997f01448324cb78c821d7c3434c578b2a1dba62ac76f0ea2314e3a5838e987f39841688e3698770eec14d90e2944f13ec2ac8a26986b0a6c7d94c339d2a0b547304c13982639746bf82d11c6639cc16483b30879304e16480fa980f0f048554bdd97ba0b6c16a8e5c97bb39ac1668e7c97b735fc6c582cf1af92f36833823493c327845454bc580ba436a5e1c9bf0bce03fa5ddc11117992ebe10b8213032e24d25cdc447109d2d062fb816908860ef259dcfe70b352bb624f85410a55288e3a68fd294131e7c3d68b2c93df16ec3a682b30edd15760b4855c93c322340da8c6093af1d3458249c9831e074c7d049c582ca23ca4e1c5f7197d26de24484ce933b1cdc46348f38e6e3392470c45f1269237e02580a9004203da46bc74d202523567fe81ee9187074c06e853d141110ce238843310bd230638a85e88d4f1a9c40148b38b6e135a1e2c6630789061e3218186914f07843be84630855212e4258ec104f63312425c22905023312422c25b22521a2241fc4dd11be149a41ac03d19e920be1598702905b11ac08d879b0bc6179c29b859704191f866768f6b0e3a17a2163d0ad060e02c2066ca7512ed032e06686bb01960b1a060c0c101ed1f1e2238443168108160cb82048f87183c4174199833223ca3dfc26d037a08ba3c5cbdd170e1ca459547618446089419f475b88de3a32202cc610b4a17b420246cd8d9a42c45e18f1a8d9b3b3c77282cf1d911af637f82b2853f0a7c575467383a6404433985730d7a1ffa339c5f71ff1189614b88f48a13072c0dd859a86e30a6c1b844cb85e62ef2264c04d0311095e12b89d6888b1c843c244278eea109a202c8a70c250eae0d2863a86fb0d1c38542b389361de482042578f5a27ba127c2af061508ce19083390e15087e422903484331b4c31d42078b4a127c29f8c550c25073e0d1815b840e3f1410640d788e6189206ac74d0f3102562a885530bba177c12b4089811226dc041807d13c102264ce8a2280ef195c24c404381ae010c044824f043e0df426480d50ce601dc04a86770ed21db40e7839d1d1631640ad41cf98621d820adc3d70509025603b8395012a1f1c71a4095872a19cc33b839d080a0ff40cd83d718823a2c32a82190d51) (ReplayFast.packedGroup 6 0x241c2dd81fb09ba1e844cd874d0f86253c2ba85f911fa2bf44bf87350a72174c27e898d140a244c0b2841e89fb17e42a6847f0b3e2f54441888d09fa1e0c2ad41fb8f5a261442f85250f5a244c045890703b6110c42d86e311fa040c0fd8f9d10ca0fe4495834f08e11b8e2dd855108f22bf445b894f0f861b8a45bc5fd003e11ec333841f0f6a20340b2894308aa23cc84887a101a2266c639874d1909217e3d6808b120e0e4c371c7a1133514963d6891e8727065c53a408b811618441c9818d0322217c0ec87ad129e1f5407685b7131a25fc37183eb12850e4e42f88b70c72216c04581a9080e007c01887ad131a1e842d9899b0faa0e4c4a785250e6e060421b894302ce0db470d45258e9a16cc2fe877503b2181c23b88bb0ad61dbc2e985ff02ca1a848208985204225fc36d85390a4a1ffa45bc3cd10bf1eb4489408b8f5a247c3d6885b0f42266c42f880d03b61dd40d4808b130a22e445b898c917306a414ec477003e00c42d985ff053a22ea045c74d0c1e181c26e808b131a16cc608821c916f2d04489425d8a760972440c1d310f63fa2076c5b30ea203b2438c5b30e6e15aa42dc85b131121be2fe841e90b71eb44b2484781b63602412c2a51d89208e65c8e368fab1d4430881a301d91b8e2cf90108dc3177c2ec859a8c3b1b8430e86e28f67020c80d47b18be220621efc3df15262ed21efc7ab07bd1176179845c8e231b543d946878c8212dc0c4466185423c42325c59f16162a2a324cf110edd191e69187831a4d18ae36b87088c3f34bc13b8ebe87a306441e845bf82fa23ca2bcc197041e2f3a2bbc197179d159e2348bea8a3b3dfc69e41f58bf603740e981f51ee5137e21f87d683f3074c26f837903f107f608185bf0af207f222ec3c121d910d63ea8340881702fc7b443cd8d4e40521bec69b1ac50a762b38737030108760138031034e03b20f3c1f7114215cc30940d7843a079c14e874d2002035c05886f3182221248468735087e1dc43bc87ad127224ec53b849b03b60f3428e8f9d10ca0df423843cd927624e424d8af708ba0fdc4f78435071a2bc4876836d1db23d042058275079915861b1870a81af079c14e874d2002035c57d451d90be199c50344cb838608fc26a44c58b522c1a247c5ff0aed120e2fe8bfa879b216c42a83cc88e717ec06e81f487c7152483443cf80fa406a1dfc5f120190ee62fd88c286ff4354191c44110490ae64d58871202908760f3829d043a0a7e37980d4853b0a74058413780fe04dc69e429d8f5a1e8458a428b8e5a1b9212fc9c7213509762f68612843b079c1fa83ef01621eb43d08af1162a2bdc2358c1714ee1ed457d420b895e124c56d41e781621eb43d58b1281af1eb40584043881e0e8c1c64013843a0ae441988471f4e004c1bf40158cae1b02007c043001e0b5416780150592035c71b8e8f027b30d473940d781ae04f46c28f8b1f6504f61d9906d1fb219947c640d781ae38cc6bc8e3b1c7a04f402b8c31185e079c68982a7068a082c717806d136602ac0e684c50b360f8c500420b854e10046d88057068a18fc357820b116e09742578d7084bb019c33580b908ee097412f882310563f4443182b9079e390c1918e39196e10247228e350cc2089c38b842c84bb19ac343875d054e0f241fe83b7196e3912105cdb100ce19ac05c89c11f86220412f82b904160f3c721420b880e1bcc1918e390416041455f41e7827a015c31f829d00f6040405c80630252079a09ec63f023e051c09e8d131b6238f405c806303cf079c72185211efa097408341e79a2636c425c81e7063e38ba0f3c66b04f61a2c8948f9e81af035c0f3425d90c61f9206bc3b304ba39dc5a18d7e8087003c16a82cf002a0b2402180d703ce0ecc12e8d7f18a239ea12ec3b305360a7c7ec8d8883cf1e0c3118e44829b156432481590d963c5206bc043001e0b5416780150592035c25784b7096605341d981e71fb209240278cf083cf0a6c12e414d9c6635e4689814d054e362a0c3c5b5117505360a38d1e81af010c00782d5059e00540a680d71c663fb46bf40d7829a010c06b8fed001e010c0a680d70c920b5435786c505920ecc69582490996363c02c8cf11ade062443689c11102086c6bd831b063e360c0f38d8c81af003c16a8015059235e406b8e2f05160ee418d831f1c72390c0c384f31c79061e324818709050ee601e8d13028e03ea145c015001e0b546bc80d71c5e1924276831b063e38e47218187090600f40238d131bb6070c4d941878d5e21b444081e681af005406b8d1302af09ec0c340d7851619ac00a800f05aa35e40a686830086192435782c9028e012c2008db101f603d427683c701ae070c6ed40d780ce02e41298473043a035c241870f10da27043d88f9f04be055c0ac8e8507920e8c1c7429da0ae36c2145c015001e0b546bc814d059200d401e80471a26376c0a380f503860f1a0a6c00f002a053401e828b053a0a9c689429d85360a2e1678e3304bb0a8468c414d801e0b3c00a814d0cd60a7414d8015029a19ac12e414d801e0b3c00a814d07720a2c14ece3305123922145c29b002a05341dc825d851e38ba0a6c26f077e192400782d5002a0b247cf825d117222f443787cf090613b40a6829d00c6021c08f828b050e03ec6bc428b81f635ea0a6c26f001e0b3c00a8e331c92))))) (q (q (q (q (ReplayFast.packedGroup 6 0x173c2bf8bc7010e32643118c05025219b401d86530cae32842888c9509a213cc25a89de8077021c5e3803b04e631d433b8223102e322438086ff012900ee3368c99178e188c602812900c616242ee8531102e322404382a9007608c44da89b9103a14fc604466d846e205c1b38c888c472f1c40b8c89063a31d4139803b046220544e08622810f327464c8087178e00ec1408231103e226c40b8c89046e04bc0948be7180a0bf4650866d104d021e5e3803b050208c440e87cf102e322464c84b9010e018c0328c05104f0c7463a4817978e00ec11b82c904fa08c440b883d17fe32623fec66b0d151f3619b8ca4846308dc1648d310462193c322839519520ddc64e4623864a0c7465287cd18e9162e2a88555044601b401985e10bba26cc0538141019d13262a78555076a13221efc871186d08de3118237104e1c842bf858b057e1dbc38087fc857f0f7c15f4827846e188c2ef858b0f261bf43fec783194100f625b803c8f3b0edc3ce46239952188c64743778aa6153c41342d9838e30da11bcc89191e08dc65483b70f3a0ddc65042379912035c16b82d917ce328411b827f04e209f464e8c75178e088c33b829911ba23fc2ebc3db068108de11b8395073a014c60d42378bae193c6478237102a1ff421e83a3076a323460d8dad10b523fe2a985510ca641aa2ebc54f0092010464a85d717cd23f602585890afe133c05648f98972326247bc30b01ad014e0298bf691d7051461b48dd809615442aa80bf18f520a610781508fc720a43f1810691b33ce46cd82d51e351e7632d889c87bf1d743ce83de91871eb455142bf88a20afc5c748b98f5a2e723c8c5950f2214ba455cba711071eac5bc442396f61ea45bc44218846108243dc3f507de0e323c6c5990f1900f601e8dae800300f400045ed8a922bd22d7c5af21350f8e2f683e283fb15040fe455d8b461572438c14b1a7d21a616b8dca890f194424343b1859e0ec242dc39b15bd010e1ea8042906b01ec41a464d8b46270a0c4c64d031120b60278d748cc3013c33047d585ea29c2176c30305d91f0e2ff88ea8ec32b0404545f981163b422bac76115e5156e0a08cb28a5303c4649444b8b523fa2174c44b05d1121e024848688c3071c15644498be215d2202c04b20ad0ee65078169148d0c46636831101ad0ec605c8a7a874f17fc66e437785b2035a173c225003200b406381de853b29143cf8a4684c31be40cb846b023620b410685951fc9079e2ca88b2815317dc0b4887b1a19022e05481e70115097e2cc901283cf1eac4b74103832e1f52066cbaf218102a6045875d172d022e054808b12ba03344cd84610152022c4ae85f9019a275c4cd40cd81521e844b7408588a61d240428f70815317e442d80a90206079c13085ed0a760b9c14e8a7311ae26042d28579162224244a889152066033412f429d81160a72173c78707b90986045895905ce235c4c341e7815217e404581e704c2245c6b583a684c3216c04585f9015229cc4bc81e70c0e0a746b5826106ee25844b189771296127c2d2819308a61d2412e88a11f3a15f42e2903486ef02a42fc8a7312f21e9c4c3898112a217b42d2861311423e747bc891484c335ac53983b10b52063c1dc83770f4e261c4c0825d093e22847ce81b511ba04041304377831e1e9c4c38981125a17b41bb43b9831e16a44b08963093e17b412e88a11f3a06d446e810104c2249c1bbc08306ed0ec61d883f112050ec66b587a707e224220f3c1e7011614a4173c7a712c5079e539897910b61b6c2028a7312c21e8437989808307169463081b50f85040e05485f90116216c0f3844902060ec414e86db10b6060c3a68b05087e0b9c43841838db6216c0c183a687631e7c1d889171ad624821d8c29d1ad6261c1dc83b08a53256481189868207040c48b9023074d11262fc808b0a520a763d6895483cf1eb447c40a9815217e20c1c1e7076102a6441855b011629cc4ab890b11ee007c0188027095e255422488ff053a02a410b807f0306256c0b48cfe889317c446488ab10d222847ce83f107f2251c4918f79069e245c23883930892257a2adc8830116156c47f885b003e00c4485829d0306256c0b4847714e612c44ab84390a7e38822adc8830116216c57e89570b4a14fc485855b12aa184c4508f9d07e2251c7bc891707260f7245bc1490a2522a62ff8a049107408c1ee48718f5a246a294c8d707bb1eb43cf8976819b059c066894483cf17c40e98543020614a41ee81e690bf17c47d4457b9046035a045c08b0f5615ea40cc20f032e2062045c08b0bf1206623590b48fab083c85a420582220812258c0f109611b8e1b380d68bf32e5c4c9457b92de022c5cb40cd88ee05940b48871131d022e066808b120625bc42d890f0ab617e423b853f0dc62bbc40c85b3114624fc22a87370af51f0e450825c8dc7259c0b48aef11461154810457b992e15aa292d0eb01ad0e9e3cf8920819b022c42d857b0a4a23e4371891b032e0e9c06646e392de150c22681fd0bf329cc4b0457b8a4a16ec045885b005a009c47c894b11521f5448d811d042615ea2baca3f20c5149642d808b0a49156e2f785fd122514964b78afd12c2169429f8525123617bc51f866707e2252a292c1970f3e033227ec53909f907ee21f829e8117217c29287ad0116216c23b855108f2) (ReplayFast.packedGroup 6 0xe3417f43df8f5a293a1e8c1671bc900c601886f3087e2faa128c5e7034608343ac825086ef1eb43d58bb086471eac53341fb8b6a3122018c1fb0efa10dc3bc838d087e0ddc19187ad0f562d4a00fc031003e11dc0c08a0486ef0ddc3be83d10f5a2a3a1e8c77d0f5a202c3d58b6686ef111c3be84430f5a2cfa1b8c7790efa0a9a1b7c6c70cc61cea029c76921421edc110805285ff09bc3a685df1d1a1e3c74b82ff1ce60c6c72683011d261da41519097061301646e443018d0609ec13a876f1a3a198471b42ff84de183c3c3834905fe39341998327050a36e47308677017200ec74942ff84ee09e41388d1d1d26209471b42d98396070462442a9839607041f88c48854f0fc41c642a39d0637941cd8e9884a30f9419b8bea84730c1c11bd0ad01ad08c632f90ce84370c2436680d6838b2c1c2b883d0831305ac70e41759a8a09ec79b417385023afa0a6cf01029a21c46a9827304f63b740248f4c829b3c04798827104f209dc76e8f4d104a354a0a0c45f2089039e0e380ae81130bbc06b4087844a154c2a886bb1fed01e613c817280a7196431d4045886202c201dc6b10c0619a441c88630db900e62ef8c1880170c0406b400180163174647800100720ecc412403980163174000804f191e00e464485dd0aa6153c2aa85cf193a00ec64a804517ce198465484c907660a8460d8bf10ab2328428c84fb15ae2ccc13c839b18ea32341eb838e808b002c62e8c8f0766002c62e8001191e0a847ec403b80163174647866500760bfc7fa403b8a9e002c62e87eb191e17742e7851706020ecc5844001991e00e4644800b18ba17742a785cf178e00ec0d48087193a01e4141805306022f9c650812d008a13ec00040878016317464783b3178e00e464485dd0a9e173c32c8377054601246548fd915d61b1c5fc801717ce0c0464a85191836328427d855915ae2ccc13b839b18ea32341eb86248077002c62e8c8f07662f1c01c8c890bba153c2e7803b0cb20ddc151804919523f6457586c717f200d45f382c90602325428c8c1b025a328427d8559144e3fc4599887702ce1f74073403b801631746478bc70072322464e828300a62f9c03c82c90602328431f803b192a12dc0e284fb10ea231445e84a70d1500ee0058c5d0bba153c2e7803a80f33274029800b18ba323c1d98bc70b1215fc5848c9509aa12dc043879d17ea32a403c8c1a810f32545f38039191217742e78ca10a320b6c27b4079978e002c62e8c8f07662c2464a84b700723224141854f0ab21a1c569886d0512270410d8c7480a700e46448bc70506002c62e8c8f0766015417f88f91fb2014c1288c0716120a2460d863d1952325463a86870cd6334c34540498546372201cc00b18ba01240058c5d00720dbc005829b18b900e60058c5d195200e414d800b07b2317201cc00b18ba00e464e865906e2323a01ccc1b0016317414d8fb3192a156403c8bc70072153c2c4857f0d0612dc26a8b0f010e06a40448be700aa0bb41248ca1072a0e940a68c8c8113153c58785dd0b9e034404485131721022606f8a5c810f16242bf80790d0613545e38c95096e17742a785cf011230dc0a48be71932144c27a8b9080f3002c62e8079177a0ecc647407980163174024c2f3191d011664a803b8a2e1faa005c00b010e306a005cc37008a012464e86450076071c00582a7029602bc257807918ea09d433590c5046101e601d814b038e0a9c05780490b1215fc2c5805180a2133a005c03b038e0504602800b195201140248c9d046e08a4644807904fe012c0a28231102a27040b98c75052a0b920b9c66b1b2505060058ca9008a012464e803b046e08a40a08175186e071c0c48c8904fe08c440f889b00f2012c46e901d044612bc0b98c74831300ec0e38229046e05040348049193a0b2415380af11fa12bc5f38325063a329463a8275223505d601d800b195201a4022854f00a2204c25783df009232743228c8904fe08c440f82a9113631d461587cc8283050409c8079860e1e74185400b8076002c03c813f186d02560288cba80f3002c11b82c9008a012464e8645073a08e440e887500f2025464a81890966326204ac03b046e17842ee85510aaa01441548c75044601b40748fce80f3002c04a803a801708dc164804500923274322839d0472207c44d800b192a05d403c8c748553012464e866b04ea00ec028881f113620544e082370452153c6c98c05055212642578172855318bc32e88dd061501e60248c9d0cd609d403c41758076014414a806d05b2029a0b9c64504ea1ff2005c237059201140248c9d0c8a0e7411c881d10ea206c3f78815138200ec11485530a9e15542ac8ff10312095c257817504de0a9c14a8c750cd6364c60282a9203a012c5f380dd02e6002c0ac9037191a0f241c783a3060d0aa601d8295054e01241148461186d05d6276854f02ea095a024c03b046e0b242a782ab220e325402486510552021c60d8c8f06ee32a42ac8257073a08e440e88750fe23fc40c484ed095e05d6057841d035205d406e90b917cd0dde1db8376810f021c01d42a980760aa42a79107192a30dc11482370076144460d8be7023e0124164814b027e32641858307180a13d43ce80b51952038c7dc8ff08a23153c2aa81c318e10aa6475803a812b052c61b40878992323a01dc5dd0b12)) (q (ReplayFast.packedGroup 6 0x1b9439080d507f610fc0fd845510b21b7c0f7840d0f0a1b1416a870506ca02c20fdc1af0062081c3a6880d0cce212453f41ed8d4e217a0d7c369006207ec0d784bf02ce28743d48a1e835f00c41b48207099607b42d8858303f6178c25f81af1716287c5b987b10a7e41cc5c041ed83f600c41b48207099607642fe87790ba631240b281ed10061fe425f81af1716287c2628c11169906be1b485fd040e07640f688030ff221343be84370062179c39287a9143a06bc61685af031a2a6c1d08b4b137e11a42b3820d0452085c198813b02860b1a0fdc03106d2081c26587790efa174c0fd85b507220aa2265c78b097e0fb4674859d0b422e2a1f6cb8506e31ea45c342a98ba61df43bc8031040e10dc26584bf06e21c8445d82a90e42425c1f686c686e300c41b482070efa10dc2888b8b0c0a17f40ec85d30ef207ec0b281ed101223bc3ff877109961e1427b856306e2310c74785cb09e2313c5bd45118bfa07642e9877903f605940f684bf101223bc3ff87710efa132c39287a90f0a13dc2b182a903b21dc46218c451d1e172c2788c4f110513de3bc85d305523a62265c38d09961e2c39e8f4509ee1ea4594836d169513de595836d1699132e1c681fb097e132c1b681c11d05132e5a587a9169912fe59587a916510dc62e987790551081e018877d040e2d843d48b5e840f00c43be8b5f00621df44aa877912a6126c3a68b1d086e0da42fe877b0bc61dc42ef85d30c1e13dc5ae85b305fe1dbc31d8511099605940b38a05142a11f41fc837115760dbc85f8509038e12fc33f84a916ae2d6c42582068997178c3be803112aa1de44a9849b0ba61dc41b48b1d09ee2d742d9877b0e9a0bfc31d85110ede1c8437284370bfa15445ac84cb139e15fc2c788a315de184c50a85a516ae12fc748457f8d8a1b2c643870489971df45ac874d0ede03740f4845511462bbc1538a1516ae129425f84cb1bc915462f1877d006225543bc89530936174c3b88369163a13dc5ae85b30ef61d3417f863b0a221b943b784370bc6174c7488e210e1607042b188b7042d14468858b5b0a7e14ec5ab8b59094a26da27bc5fd0e5205bc77785eb112e18dc40488ed03d21e1406886c509f2145c5ac44c98b660bfa25fc74d0bbe183c252850885ff0bfc399876e86d300c41b4841394b21ea452b43698062290c3be8a4d06d227d4487890d086e1de43bd85df0ba6183c3a685bb082628ec1b8849b14460fc4524836d1e821bcc3cc84450c4e1d042538ed921b23c42253c27504fe3bec18d8f2a888b18ec14286631df609d476c441380620da41fc89f486d300c41b4877d082629342228a490f6a202c519444583521114230c5e7042211a40e744458062104c3be8779086e30445268a49071a1f7a209c03114850da61b4803114ad0da601887a914b10bfe32b865511750b6600d80aa854f17c4464403180620a9c3d687ab10162cda153c0310f5a2a043d6877d0062304415382d9148a1eac3d6877d0ef20e343b885fd16363de44068f9d0dbe21944a18941166e1bcc2dd8a2309361c842388785068e12fa16ccc1100620b643d68b1a85b31df401885d30ee2304416c84370ef21e1c3d687ab148a28344a18941166e202c379849b0bfa06441088a81079a3a4c74b8667083e2cd41fd8669101a05942d9826f06d21b7c22288c685b31eb458f42a7915e2c5c53e414d8f5a2cda018c2d90e9a42343be843700620bfc16c82a7029a085a1b4c63f0d5a1a242c986dc829b1e3c3be843700620bfc16c82a7029a0fec35183690e1509460338cc4829b05343be843700620bfc16c82a704a211a4108425184a208420a6c77d086e00c417f82d9054e1de41c68f8107220f541eb887b0046006c70e814d0f5a280c0b38a3c854f0a9c0e0877d0ef21e3c1f8838d07a21d343ae85df0ba6183c3c381c707f214243b4801106de11842538ebf1a5e3b9c771866f04f6019412d88451056218c20944a7872e38947018e231a1219a413d8065083911867a18d4d1e823bec334827b00ca3b6420ec64510890f462dd874d0ef21dec2ef860f0ede06ec53a8052854f1de43be81c11c3a0f447a8839b054e3cfa1e8c74d0ef21df42ef860f07e206ec2848765071a035479f8679072e3b74110866311e10b6617f82d907a21eb43d580310efa10dc20e8e1d14ce059c516441d8efa0f441ff82ff04221de41c8825087bf208486643d185fe0f441ef821087a30bfc16cc7ab0f5a0f443bc85d305b22ec21efc46907fd0f463d687ab05fe1df421b85570e521cf41e88a6702de070471343d18aae0614713816f13f1062e810818b084d0bfe17f83d10bce26fc1ff846b20610f463d5877d086e00c417f88c30f5a1eac74683d10f6a119c5a943d18efa2d9a191c7ad06450bfe018877d086e0bfc1e883df1d1a1eb451b87b508ce292a1efc77d07bd0f463be8031086e107217fc0310efa10dc20e877d086e00c43d6874d0ef23a3423083d10ce6120c3da82ff07e224144838a29093616cc74983ef07b6280c24cc3011c990bfe3bc877d071a2d4450985b507f20bfc55b44618f5a1de43be8a8f0906285c1f885bb07f20e3417f8abc82e705cc78343d180621df421b83d1083b11ac74643d180621df421b8779083a0f443d683911d060db46088a86883b1de43be87ad13fa16ec1fc83f114de) (ReplayFast.packedGroup 6 0x19ce1388ee089cf139c361466d8e221c22332c6d50d361c3232ad00b11be347a31fc1d918dd0dc663480d6835f06bc37b418d8d8a0632163c34d058d04f609e881106e2145e3a6873507ee007a289c6d70962441c38641e583b231a209ec1e50bba07642f884071022304437984e506e203544059041087e084431f85d30ee2178c33383c5101a0abc22a81ef01a2145c28986d70872035c61f82cd027918fe3d68a988bcb0b6c18544e58f5a2d22161c01f2081079631f85e4821303ac27281e502120b0a10cc6cf0431190636b852906ce12c4078841118b518fe1b89023102114a625886c70a5114de29b808a8c631b5c382462f8222053c311c0eb2009184e21882bb114d180e06d81e886e31eb41b845e58f5a2d722f0c0db0696366a2eec5dd16ed097e12f8cb4826f150409b45dd8f5a2e92243cbcd090d14d637685348b9f01546e445cb9486282c5918b2916422c9c0b483be8b5f1e8459c905d176516963d08a688b43117c37a85e4817702ec3d087ad15cd163e37d830a8aff162c2c4888f0afd162e510879f143916264088b848aff0a7458c8a0b1ffe2c9a2b1c56312ea1e7c4b545638f421eb44cb446188c209c42a8c2731a8914c67748f3d05ae36aa262c4c51dc1148e1ce8f2e8a2312dc27844f7802e008407e44f180ca19ac85d44cb8c821d7c128444b88f6112a146c28d0cee322a264c4450679131679182cb1e6912fe71b8e61059639ca253c47908f614bc04542cf859e035a252c6ef0d261c2a1efc0c307bd12662c18c5688e7111438444619de60b2c77a444b88f214c404544458dea022c216441d8c0e303a16dc14f06621c22167c8d9059e0b6c1668da685b73c9c167c2db059e36620efd04303bd0f7e02580fc87a34284354401b8052006c07a43cf98de3e4412e43c583b631fc33343bf88fe151427443938c4e18c48664391870a1c7a0fbc5ff0b6622ea0f5c5f103a61fd43fb87f91f3a115445281f703d60494309438d88e63dc2180c30114de1eb4536430186020e3457287ab15910e3618083698f521eb4565430186022adc3d68ab486030c041b4836f947a1eb451d43698bfa0da455e8ac9083e05943d08ae70e9a1cd41fb85d314062d041b78ae086d30da43cf8193089a07e40b287ad159a1d3439a83f70ba627fc3eb8ac706df16cc4ce430186022ac455587a705fe2aca180c3010f6a2af41b4c7ad15750c061ca8ab7156a1e9c55c82ff803e20c2163cffd18d10aa63e38a8908822a42151c5b70e9a409a14fce791a3e04b46c3424f8b6e0fec1db876e840f16cc2cd41fd9456428c2ce85a3145907b66af87831ab506be3bc877b07bd0636068824e80a70344362830a8063059c1e7401f831a06bc00f85bb0e9a1df421b8369040e07642fe80310ef21dec2ef85d30c1e014c34f83f1071a2d2c4a5880b03f62d24264863b03da1b841fc8509036e0a8c0de90be83db2a143a687710cf212a433a84a501aa2d1c3b78b45087e1c842d2853f03fa184c4e688a319961b7c7d54053831a06bc00f877d086e081c0f6846b0bbe183c2dd819707261df43bc83c9071a0db43ae877b0bce174c81880d5041a0cdc77d83f90382071c1e880531a9a06f47a0806504f63b64335841c83db081c3be83c9086e06341b6801f035e00c43da877d0ef20e342dd874d0ef6177c2e9860f1232246c1fc8a23093629b47a084450dd603542538ed9037b0f141b7418d8062007c0d7874d0efa10dc1b485df0c1e2ca40c681bd163207b421f846b14fe084c0c981f902ca14243be8779071a24f449f85bb0ba60fe424d8a2306c62aac008836f038e22fa0b9c1731a7507b614f81ae837b06bc1f8801e831b06341f88b18831b0f243be8779071a24f449f85bb0e9a174c1fc849b14462aac74983011c9a004437081b7037a0dbc68e82811c6d007e01881ed003e2c64505877d086e0da41548185164e05a40c642a9803e00c40f68b19127a24fc0d7874d0efa10dc3bc85d30b66132424d86e501aa159c1f783db04222aac72683011d25007e0f681af0efa10dc1b4820703b200c43bc801f142228740fd82a9143616cc230890112061d3424d86e51d2603541f783db093227fa154c031003e28740d7874d06d2081c0ec85d303f6132450d41fb8b3a404200fc1ed035e1d343be843706d2081c0ec80310ba6059c468801f100618dc5dc84c9030a2d240c6c4611bc9007e0188369040e1df421b81ed02ce07ec2e981d9035e007c3a6818d169611840ec88d10ffe3e743bc877b0c76059c2fe877d0bce178c3b88c43188a37944df85cb07222a6c241818f03ee10fc37282691d2e0f94291888b16fd06361b4820703b22344401863717721fe4018877d086e07b40b381fb0ef21dec2e981af003e18ec2ef860f0f620aa42d982c710160bfc0b38de507de3e541df844b17f2063403d8a6d1c6e428411782811ca90bfe2258a84858f06bc2d9820706d200c40f6874d0bbe183c1088f95031a166c33c84a50952159c5a3853f16890aa60c28b491bca1b942b38210803f25bc00f85a92022259a0fdc227044a252465e8e0b1bca386c204821108d238720f6c20703da0db43be877907920e340d7874d086e3a0c424821083db1df43bc83c9071a06bc3a68369040e07642fe80310ee2174c505893f127a064459481ed164e16cc17f8a230936))) (q (q (ReplayFast.packedGroup 6 0x16cc22f81eb022e165c7f3849121b224dc2438571026e2e7a2b8c6a109ad121e237834d069e3a6c2438e38834b1d3c4d78f99034906fe2a08b9f0d42091c24481bf09a510b636b8706858b12342b5420f91ae1192102c3f1070904262ea81d1194503b63d0880b0212014c23287ad058a17f45d48b6901da083c1fb843716720fc41c2836d040a3a0c0ee838a81db2da42de842d1672359c3ff880310a61fe42b880ed16a915f61f78ae68ae311040e2442d8b7a0fac39b838507ea06444cb899b0b6604441b185710d421c34385876f11c61d2c216457195ce2e7c2b885ad010605940d988c70ad61fec2e8847d10fe12f483e8bac858b1eb458885790afa265c4cd811108be0d8c0f5859907f616cc351876f0e5a1ccc2168f8706820b14382457d8e6e0fdc3d6857c8b1b151466b457d93361844088845f06c615f40f5446590222eca076c1a30c2203b43a885b302220d8c23281cf1ef6327c2ea90d30e5a1ccc216848b8ed21c2a1dcc48b0ad5042602984ed10160ee43d681090ae6266c4cb8b390b1a40242de458d96d217f40ec8167203601ec26d8b9f0ae216b476a83ef16a915ce47987370b7e0fd40b285650b7a1eb42b8cb6915ce2e7c0ec85fd0f6504262d981088abf0db40b3818a89b71a8462f41098bfe0444084845f06c6112c49a8f7b0342116c01989370c5d116e111822506750ee609e8bb285bb1b5c06b40ff8c0e413a029c0ff08a21e8416e805301fe0ee21f2c6cf0a290ee61f883f70f5a0ee21d0c74f0e961c4216ec0ff05ba1e842de437988620aec89a8c7685bb014c07f87a10b4605a42fb88810f5a2a92113cb5516d21104113422b888a11ec83f808a82870b746c04053828603fc029845b0f5a1e842fb8b3916d205bc3948ce9115a15cc2b887ff10a63dd428f405382860fc41f2814301fe116c3d087ad032e18444f985770d0604641fc8b3902de16ec2ab8ae7069e014c2cf8b9f0d422b9c0e381c104560d7c6828c1f1c2e09ec5008dfe84572b9c59c843d162a388c70885af1a1208ac18e90ed04f637ca029c72902de17dc808855f0b92225c31b8851101223b41d0837903d21e14114835f0576014a22dc3f702850f962bc8142873f1e843d68ba886d71e843d68b9e844f076446a41fb9eb63b8413a8f04828703fc0a181fb0f421eb45178b3916d2168c3e841fb81fe050c3d081fb0f5a136a0fdc7a10b7a0ae43d68b68828703fc113858d0f4207ec2fb85bd0b460e143d687510346116c6b487b91672085c3948bb92022050c1cf86370b920dac47683e50f0a0cdc612458d844e03fc3d085bd03221eb43108b38844f03fc1f58227070b1e84305422788be1854066811b03d618443d0808b0b3216342c385bd02d23ffc4d587210fee0fd477b876f08aa1e3434c86ad06f20d7c6318be1044e0e1421646ad8f5a27ca30ac7a10c2207ac22f811106c6112c2be872107d616f47ff860b8f5a2d522dec7ad145d15f62cc858d0b0e0fd477b876f0f1a1a6419d8343044a10b47cc83908acf2c541a48ae68a3f0fc45aa44db87d62d521dccb39154a18545aa43798c06035a154c11b0d0507ee0b783b8839f11940e741eb83c2117c0ad40ff81fe007c53c80ff03d607ec07f801f1f9907ee46181d3029a18540fd8b5281ff03fc1f482a8858f074c7bc837918d10aa63d681eb16a60b1c5518f79101a11542fb8c1716ce19e422382a90eea0f141578aa303a6182c2a685f70f8a136c22a835f0a3e2e9c5e4841d13e22eac08a8c008a3f034436b830b07660c32154c7ad058e07ac60b82a916a62a8c0f585f703a6035c7bc880d08aa31a44f88c6f174e07bc3058b670a9a10e43ba87c5078a1bcc1b187cb059a3cec5d5851f1e69145e6488be08977127c29c84ba858f305c07f81eb0bee2064130846b01161bcc3d688491f9a1a1c4c889f108d21d5c5db85e720620b1c1af851707e609141a78c8b038e351a163c7ad16ce076416380d68a2f0fcc572446996a611045b344638f5a27c20fec01f14f103fe0f5846301fe07ac2be851681ff03fc0f5846903fa118a234c75908d2068c3ca85e7137e1b2c10640ff83d6118c07f81eb0ace15f67ea87ad16ce2d04551456781fe145e0f587ad0dda2d4a07fc1eb01fe118e3d68a2c81ff07ac07f846308d2145a07fc1eb0c1e155c0fe87590346159c07f8bc3193e027437585df0bce23c410b820d0b7a04fc34d870d0cba134a0fec1eb03fa145e3d68b6705722d4a0fec1eb0aae07f480986ad04be145c2c285950e8a1bc410b813f0f5a3dbc0b4854d16a62eac0c8909b0c321fd423e857d09a2127c5ce46ed97362a8a2dec5bd184d18662fb8d0d0c321572366c0ff07fd1b2e0a182168d5f379474785591d311ab62318f828d0f1e643cb85991f2d145e80984630b3224d20f5c51703d51586011819520c107ae17f83eb0d0e15843a6902307ea07ac846843f0f5a284c50188431ef107ae2d18169031e2d045cd8fe903d62cfa2b0c6870e9a1cd43b087790e9a423421f87d70f5a1bcc482899f09361582343c74d101642343d6868713f90bee17d80d68d531be404586e48d4f23c4820469f855e0cf21adc35b01ad1a2e2db876e89e312e427840a9831e074c0544687a002119c54782b9150d0fb63578fa310d50dde1bb83ec8d07065c470467983b207ba272c4e516a1) (ReplayFast.packedGroup 6 0x1ed40a6846b154505f600482bf034a00243d68b670eea014c5d8800502fa2cdc2fe8165115a1ffc42b81fd034a00243d68b6716a611a467b414d886e0dfc0a64159801200140ac81d5057d05660048b53001200140298bb1034a2d9c4f881c515463de440686df10b2115422185b5035217f43ba886f0f6a424421383c502ca056401f80b706ea05c43f687f30fde3f0c10187d903ae2e9c31f82b514f6185c395878483af13b446580e30e42443a0eaca7907d2007a0e2c991132640220d9c6e70582139a0d6c4dd03ad069600481a50f0e0afa0d2c7ad0012305c5da4005800a002422840758e921ddc429885710020f4c20680750c11063e3168639045500163d68c11001228b40d28aa3031e2d4c2238f79101e3e743fc886508e20d1c00289f1069a07d469e834f16262e9c5ce8ae50de610b2002c00916a606945518f791f3a219422384710012069455182110de6305c5b38009145a2d4c2238f79101e21543fc81c5166e047c40684550eea42441e282cd1626100c05b82cd04de08ec1aa9093000a390a0c5c6d50315069600481799322264c029837708d61bcc7e690d10d0e007c084c17f02f2410a076c47908f614da03ac253055e330a023c0e500e900be18683c10615009620788b08013011c01280090f5a0fac01782ff026a0fc41f785fd03a61e8459c8a2f00622b9a017c3eb005d0026012804700a600243d6810901da0bfc6058385026a074c3d081a5043d04d63d089f282131eb4017c2ff005d03b607681350f5a06b41c2894d021106b60e984471ef2203422a81ad02121e840d941098b66183c3a682c319d6087408441ad920a23444a0413581da1eb42d9802f123a247c3a682c319d60426122828a81db06b40764009808e009402983f70f4204240d687ad001228bc5aa8c0b13e617f40fa81350779002639b85b300121d34151821d048a3bdc0ea88fb120a25344be818f0a3a3de20d6c2570f5a2d4451485fd088e064c7bc81f5058e203c7ce85dd01ae1fe443286d71a7a11c45cc83470fb5042607687ad0e6e16cc017891d123e1d341228ef703a903b63d68aa0804b011c0768109004a0fc40d640258f42011c0768109035a0aec0f2836d07f20d8c01287670f5a074c6058b551336265c10f856706e30e84386436d8f4200943d6836303a616cc5aa89971ef217f4406841f08aa09140b281ef01a20db43b7872d06f10db61b185b30ed215ac672910102a90aee3d0804701da04240d681e50f5a00941b181d30b66302c5aa899b1672265c10f8f790f6a17f44068b69083e11540b281ef07f203442b382bb0e960e8462386c70ad61ccc3b18ef885770aec573899706c609141b6864106e21cb43b48379888a1c2a1b8c24506c616cc2a7876f1dee231c2b586a10b9a174436384970a120c2c00b84ad0df62f8a1b6c245038e0aec2a7836d0e5a1da426489bb002214221b6c2bb0b661dbc77b856b040a1b1c2c742458b661ccc34c876e844f1b0c76185d1154e231a107c4450869079602381e501d9081615d8516835b009410881e50f5a1e840e98b39145e059c2fe88d120361ffc03d8f9d194e06b20f2c7ad004a00ba0ebc539098106ce59c8483145d04261f58108834f1cdc2d988f30d8215aa084c3f70f5a011c0768025005e0e147bc8f9d10ca302c39b83f508e2203c42a87f9101a11540c981d3042216cc2fe87a1083e07bc0848a2f15ce159c0b280d1118e174c1bc846d0eb60ecc71c827104fa1a140d9402f8f422a92012c2ff0ec21d3430785b30a9e1cdc1f583f50ede0a8c77b83f70d3208440ea8025003a00bc05681a717ae17e20eac8f10e6906fe3548d4a81db014c07687ad0f420bfc5d940ed808e014c1f587ad01da1394550898d16ca262c3d084471ef217f43ba83c5176620347ce82af0e9a115443287350cf21de4068849b08e20d1c16680d70e161bac37287110317091418540eda046027e3d08464808f1e843d68047013e202c07681d50a3e2da43ba85fd03b227cc4cb899b0b660f2422081bf16720db467b818b10ba21640b2880710ce2f240f2847117522c541a787c30dae232c573872d0d463be20eac047013e202c2fe8b6903b203b44f98a2f03aa2d541f58b39006215f20eacb69079211040df855f167106fe2fe857317520fd406e8ae7069e089a09ac9c51751027e029880b0f5a2eca023c0ed008e235c10288d7042e1ee41c240758a9e1f0c2ff8f990755011e02980ed0f5a01d446b820f013e0dc408089f301ba26644ca85fb05522eb429e84dd037e0fe4573834f026a20fc3f484a108aa22145e481e90a0213fc0eb81d50d92011c84143718d06027e1e4821717a2085c46b8997133616cc0f5811b022e165c2cc8fe706e21a84246876f09aa1cdc04f83fa86e327cc5d6853d145e13b45cf807f0ca906fe29e849f107e06961a783f915cd01d63d68074826f05dc0bd904280eb235c1e4820f0b66153c0f086111336265c5d489f30f8617fc24781a5026e065c2df83f90b360044341810100ea17e439681bd11ae18440f0854f1336265c3e185ff034a0fe457385b3032e166c2478bad0aee06fc1b881c1048d0dc624e8bad0bfa2e7c256856f0d221f9c3f481c7036a115445f852706be171c1b84137841e235c4f98217145e06445e8810111ae28bc0f0899b132e2ea42478bad0bfe)) (q (ReplayFast.packedGroup 6 0x369a171c0d700360d5422880051082036c6798d6d0252368a00dc213186500261b1800901860b8c18c908101ea012c00d817304930c542e3401b80120b8c06180fb01ea012c02b8aff21020c6418a85370b8e0afc22885c90b861a8445480050ed20dac04f88410be6152c3c48b8c8013002417a80d70b12002417a805509b22c3407d8249001f035c00d83550426003a00dcfb3057e07dc1fb83d9013e085c3574009803600221e3c01d01ed05660b9837f0b41002600486ff06be1bcc06b851d0ae202ec2b7804b01ea208c0e383c6803705241b3857a80130d7c1b18d390e06002425386a10566035c2be801b08a202ec1b58005108202042a585410b3e25ac5bf804b0802082a004c35f01ae0d8c07d84a70afa0afc00484690d36181c82b832102b1181e1aa82131045002600485e58e86165484645dd863e0c6c06a4147828e012c58145c38b86355a2e4cf0b1dce09cc6ae45c7817603541b44469883e11a42a585410a121eac5bf44698b8e2db42a18b7086d70dac23445c78f5622e22e1cee104e63c121e8c2bf0c1e0f42169cee705a63ca22dfcd5719e6049467d45bd9f4a37122afc55f1ab914467b08f2505aa3692278c4b51eaa12e46aa44138f5e2e8a01bc0371ea63d546d08f031aaa14f4278403789a6104c05d86f10b7a3d6c0068f051b46190c01b85108b7b12d4567441389a6104c2de8b6b0f5a2e4a0a5c14b186516f625a85bd1eb512d625984b51ab116f6006827b1e09149e29385a5024a16be6ea82751b8916966c882751b4915766b68dc71baa15746e244f1806e13c22b8c5711ec1168e7ad8ee10502355a2d0ce371c9a09d4749459f9a5e356c1698d408b130524007457d8a3e3d72292cf1f1dba0b4c7a744138a7a15f42098f0889e713cc7ae85251b4d027e04f85888b1f3d5c6d082d51e4115f629e830d04f63d8427d8da48aeb3bcc7848d97119e3c0a2b9c5bb07f5157633586450d12430c88a41738aba05ca1c9c46706360e4c136451d8a3a3c222b8cee305a63c922aec55d0adf09d413d8d2e8acf37141698dcc8abf35047d28cfa85f30be426380830b86278a17cc08100fa170c17c455d9dc635641398f06840f153c103453d9eaa355413d8f028983130423f809e8a6f305c35f87968a4b13d47ab430f861e1492293cd97024a371a279cc1d09f213cc6d0451f9e460b4c770451d9d7e0b4c779413182621c2228cc2111ce509466e782511de9145e8788cc484af095c6cd45138252373a284cb810f5a2eaa0e4cb930f522e520dcc1c90372166a280c221044a086a16dc2db059d13fe01080190159104e27d8d9682631bcc228412b825604c2191c3230825139e273827104f23b8a273cebf04fe3c1a272cb4b165226f45c244d58f5a272a266c7ad133d131e4d0879f133d1306234847f0b11126e24d8f54895711a42c489e109432dfc24fc79f1705126e6e88bcb1e05048e6d081231ba1124642087ad02691236110872f17f9121e4d7863b0ede154c46044838cc21dba210c61116750ea61ee899b0f420ea220fc421083d118e6d282791b2d04ae099812d1b45041e0838d57025633ea21acebf1b8a3b8c2658ee885cb013c17241bd877606f21cfc39f08c50da621a8369159111ee02a805d0a31119e2338bea88f3160c2c2868120dd11c61fb80ae88d3170c5b8445188a211963d685a488c72df43cf8b7888a73c3478185591c050c366798d5b09f63552098ccf302620032093c12719e6048c67d42cf861a0b3a093c127025a35b20ccc12d1ab902ae05580af0b760662228ca570f3e296a223c28304ee3c1a220c7530f2510d63d587ad15c910b666a8cc90ab2308a210c7ab08c5107e4ed87a913b10dd633b876d06e90ec66a08d5b076233ea1d5c3ab062110160a28e3687870f0c69782831dc50f0e13f827d1ab10eb630f827d04e234ea1d5c1451ce5041e09981271ba5018e0318129020d0e9e28785071fd610841c881f506850e46329822500da0a64194804b1fd603942ba40a780da0a6405580a7098e13340cd859b0eaa11ca1c2c1c321ed0dfe0e38216816b197c17b898280f302d403c80670fc50de632e86c086eb1d9c142436d98162e342298b4a86ab11ac3798686869b012c5f642f9933e020451242e785ce2fca007c00f1d290b1e6c082d71c6d050e74a81431c6d07ce0ae81f28583001416042c38592001407d8dab0583036c06f89d2857b3b9c6d482d11e510aee15e834107060cea15ac9dd00fa2b320eec0d1112106760ce81dd02b50a2e6a28f35096a3cca051c0a309ad096e1af863084af35140908dce828307840a042478d620196032822b8cde096c65686dc843f1b5c28980f10bc9087617c80d68417129c2554203823616820c7c479031d00961d6802483fb1dfc1c841f5827210120f2c2f71875075e2fb855c83ab191443441c589da082a0d2c4a7105d05fe12383c30ac905f611784c882f30d7c5f04159803a06ba002c7ab0009053623581ae821311ac37990d102121a1a029c17f074d00be1af8c4680133c641908cda800b002415f817d034a00243d68b670eea17f40ec800500a62ec42da8159029a07145a9846902f22a8c0fa82c71ee60f145d38b13101a0abc46586d706be115401780d10cf105e600487ad02f107160a683e9000905360d280090f5a2d9c59b81fd16a6) (ReplayFast.packedGroup 6 0x2fc01580f905c2012c08e82ad04622f7c36c87930b2a2aa20cdc17501720afc0c7c6a30e1505d61b080b88003319465782cb000105ce7718da505a23c920accedd1e3e0b446cf4121987e360205cc0b90242129c38580bb06d20acc49287ad1251048605c833d067e006c090855b027208da098cf350ce63c12094c4e71dea43c479b412181720484183801b067e000c36b90de8037006c1d68ef4824302e419f833d01ae42b409080bf00d2023402580f919a21c2c08e86a108d60afa090c01b08c23afa05cc0b90642171c1b180030e020562073c5af1b8d02e6001870106c6039c6e38dd91b8a374c6ea866f0c8a09d405c8005024228f43d387af0a8618742c9868881732b2405c89b081cf0d8c001870100de039c09081291e163d8c77380670c8a1eac662412982523c147708f231eb6019c3588645198a1e9411541298a4204a456e8cdb1f362b642a38ad4825314843d387af0a96187446681e3116a1a348478f0682431eb44dc40e7959226c405c8f051dc23c8c7ad80670c8a33143d18f5f0d6208aa05cc5490a862b0c2998ac480df0d8c001870102e607ec0738521017201bc29385a1038e085405783551f0a27b43d389ea81cf3c2c7b182751dcd02e6001870103f605cc1b1806f0a4e27547cd80e70b4101be001870102e60d8c1af804b0b4221c40e3806f05c20854057850d06aa133c2db82be8093012400b8624814f3cec78d8dcf06f63cd2035c67d1915018e1e18ecf1a8a0a0479b400380c61c3400182970242018c001806b06560b3a035c1210de60484001832b00c6086c2e78259167a0b2402a80b90006048419b867b0262001411186e9088a1bd42a98639014e047c15f80bb0d4212344d7836b00d601b414c882d223a066c2fc406b857e01ac04183f70b15029e2a985cf04b201540318131000a000c1118841014e041e08381751a890486031870881731a6415f406b9a8a115c1d84009801216fa031c0030626018c001830f00d6369c18e8dd71eba04941af828701ae3ecc279851506c60b044d2406b80060c7c1b1870300060c74076835f00c60c3c32c8003063a0a1c11180d71f66186c18d81af024213cc28a800913ce27a43d389d280c7018c0358063017236dc00140b98006088c18e86ff01da375c05c8f5d1ab604a40a4406380060c7c0314157857e22cc1b5406380c61c0a0a4c41f05661242031c063028f0d7c06b40638faa000c37f80b900c6167a05cc31d0dfe03b41498223028e1a8434d831b031d018e3ea8003063a159c28f812905a614840a48ec90172018c3f288630c3a1e2418d852482930b2418e8157000a052407d8533134d055e164831d02ae05260a48cb882af03ec29989d4824f049c12b414397be1e4a001c00302861c32001c0030d46052c0ab418f835e0afa0bac5131e69055e384814386c2000a090ccf305aa3502035c1491d2900260048da30242374a004c12f025235b2001c0090e1a000c03586f3017501ae0048003031e14040988005124e0acc05d405d8ece1db41a284c30155009e0ba827904ee3562001c0270012000c784814300ba1984171405d86223afc0a28872804f00240018ef51e12050c69d83ad088e0bd400482db0cb2002428080550b9e3c441d281a480070024386805d02ae198402780090a02196430d882517f2000c1d281ed0d421db43b383f7015a009c035806f1446081c2cd9107085a027a0f6c15700ba20941d286590cc2002428081a5813a0afc660870882af00240a1805d02ae09c4202831082af3ce41d58661034901760a1800900360834098800502ae09e413b8d5903da3c441dd805d00aa2bac294830d0845055e0988f391a8a09ec79b81a5000a3c441dd805d00aa2bac2948f3302ae366a0a1c2c3028634ec1bf8e4c828700241618ef51e12050c22382df05eb1da4171c7831e190b7e32c80090a020afc04e814d04263932161c1430012063c106870d104a1a84238420d841a09e413b8d590ed207b2106cf391a8a09ec79b8769034b1e0c79e418f80121c240a5c6f3057d050e00481431dea3afc1d6837f10e5050e004801b0286006c1bf8e36828709c41bf8e7280370eb42a88ece801f174c81640098012003c00d814305be0d8c0a5415789f6108a0a5c0d7062a0c5c18c868701aa084c20f88470645050e007822502860da400d836f000a249c35e83190e05050e1b1800f0632003c00d8143001214543b082250e06195c18a81ae8287006c00780090286107c1918005084603740a584f31b2e44042d24143844a0c640d2401b801e00240a182df1f66006a0a1c363001202ec22880051082055c007818f06be050a0c7c5d52095055e228839f01ba365c2d286ff0e0613cc880814b8b863f040a582731dca13e46c8414b9ab613e4679414381ae0c5418b8143042e084c01bc1970419003e004800f061e0d9c7d9851501ae163c08f822100361d840ab86bd0a22190c0d2814b006d055e28a8323000a13cc211401b8a2a13cc1cf400f86be002406b801b001e02ec379846b0b8d003e004830f0442035c00d818f001e0c841928157009e2fb482181c72179055e187822101ae006c0c78fb30aea163c0ab814d0cb21c0a0abc2bf08a2001442080db1b4e33cc0ab80810a221a841b5400f81ae006c187835505c6260c5de8663001e114416082c30f06)))) (q (q (q (ReplayFast.packedGroup 6 0xdac26081c51e6636847818f55024601e2016c01b00020cbc11280030dfa1bec22582bf0eba019c377802b07f20fbc1fa82ad00f61ad406b80390da608644d7855300de00b40438099012205442288211000a234c2bf85872055021e1fc8003042e021c06682e6805b08947f580c30096141c2878f99005a024407a403981ae000c00d86fb0dfa00ac15686b5073e1b6432e865b00720f7c094808f21f100e609480ab02e900062b180030036112c00086d7073e1b5416486fd04721bec15f875d00ce1bbc01583f907ea0ab409483a10e2201bc04a8039023e02941b584c109363cca01cc601007101be2d9872d0edd00e6164804b018203dc062803880cf31f46338ccf181a019c32285168073154c2f4839f057e000c00d86b50bce1c7438a84870b6e16cc1b58cbf112a027c26087b708a63c8476f87bb1ba10006001801b0dfa08e437d802b055a1ad406b80390db21434283850f000234e487f84be80ab00144b540018006006c37e82390d6a035c01c86d90a1e141c28680010852131437d90fb0dde00ac156844500aa43fc0cd40558006006c35a86d90a1e141c28686fb0dfa00ac156804b1a4a00ac001801b0dfa1bec22582bf07f20fd415681290d6a179c38a848703ee16dc04f836b112a12cc2298dd109963d6201cc00300361bf426286fb21f60afc3ae81290c7a197432d88e304a20dac21a84b305963c82016c225019603945e9402b8036000c37d86fd012d006e015800300360bac32f806f00aa1aec1128039024a03b400c802d0499006e02a802b0006006c06380390daa049200dc01b000600ac02a806f0d760894076802d8e16194c07c401b800600b436a8055005600e407682250d76350c3c9806f05e21b5c3bc85e31802039c1b4812900360654671910102621c4c27a81c9084622ac29f8412807300e404e832d01a900e6112832d21c100b6001802b00aa01bc35d8225024a00b406180c7015a00e40738368807300b401c860f0252006c3298d4302a21e4c3bc88f119c619d40dc84fe824b305c5f940ad80aa305c07680d7000600ac02a806f044a3fac05680e785661c2a056c369083e0d2c0ca8dcf024a3cd2037c055000600ac056865f00dd02b618b80ed044a0c54870406f86c2000c015870100de0922055c2d70869023e055853080ab01543858363011e0a6c001802b062e023c05a82ed00121242047c055011e1c2a055cd97099635b204bc1290175023e1b0805500de02ea043c2c70a3101be015831700de039a02ac02b00aa000c25382bf05d6194c35d82250d461a444d790fd049a18ec397801903fa2fca02ac2bf00aa000c01586bb044a1a443808087015a0d4409880ab011e0bc436b9101073e1c4c27a8194811f000c38083510d76089432984a7135e1a4404386a10d461b641d38135012e023c2dd81430052031c1058151095a06e20a1c2251a9233842b0413592f604fc10884ff02862fca055c6a106d6194c25389af0d4602ac02581990dae0e7c2a38545026a21020ccc4a70e02035c22885e1029106566cd8d9704e236420a1c45f068502e66328caf05ae2fba02ac05500360afc056c6a3017501563808002805700ac05c804f0286015419f80690e161a8c350882507ee02b2086c2a1017f013c32f8221049a44741d08648817302e40a1870a8173050c02a80030056197c11086a30d421a4425386a701760dac5fc87690eda02e436b839f1f960a2c2b5809f0982114c13b8d548173197c5fc80bb05da035c7d990e3051615ac1fb8349013e162c05c80830219009e01380bf1de905d679984f51e69050e02a802b0006050c32f82210e9a1c04253847903ca1dba0a1c02b053600ac00180b505ee08a43808fb309a60dac05d853d096a34cc25b8f5a825f0a8412640bf804e02fa095c1991b5104361668d40817f111c69d40b99ae636842ac8daa80cb04ac09740558172000c01582bf021a129c02a870b04de1e1c32f8221054a03e40a186ab0da2035c05f82cd1de63ca40328d40817f36a46cb8d99048e33ca02ac02b04420afc001865f094e05d408680b900aa0c0c05f870b01f21b3c07e414382863bd20c7c0f90e1505d605c833e821b000c01582bf0cbe02e404e8221067e05d40e586d11a861e4c00f824311e21b5c01c860f021a432c0c7870b094a02b40ca81cd2141063e0ba81110e16000c110809d0cbe350c3c9877905da338c0aa8fcb031e08420e5c02b01720afc00181750cbe09347d9804f08ce100c385818f813a0bb401c860f0cbe08840aa81cb03760f4485090c709a105d611080030cbe02740d7836905da107c0c786d70da2350c3c985e30ef20c8c002842301ba366c2318ce31b4605d4234418f85da197c06b824d0696013c097cd451b3604bc79a40b986c602e20bac52f0f2212a483740b9805602e400187010cbe129c110823321c20afa05cc003005602e405a8009083d02e61b082ec805702e40ba818f0055066e11c80f1033500ae0158175047202e400182bf067e04ec09c82310e16000c0cd84a70da203e4191800512d61ea44b841a596e214e45bf419b897e035a0a1cf1b1e76091c6a2402b82ea02e40c7819b02ea08e405c800300561b3c36986d7013a1c2c69c80f8805702e40ba819b067a08e419f90df000611ac04e802b0daa1b4405f82ad078e03e66a181428057) (ReplayFast.packedGroup 6 0x2040a4402d8006002400083290666004c00682ed00420cdc23385c7004e0afc03186a10ea20ea413482230dae1c441bc83d707e21da43b6803b11ca1c7a013c2bf00c61a841b5813b022a0fc40cd839f06f20a2c3ad808f0b16020c6ab40218006003400982ed0002002419980730446322c47a86270c6a018c0d780ba802700040048337004e119c15f83eb005a009c0008009001a0cdc2338329047209a415f875107520ccc2e383c90446000c8718bf10d8e0b2436b871100b20e7c38783d707e200e4037809f00423c6c7988d9b1e763cdc7958f33016e1ac420486690902004a010c02100f100ee17c80171aa900e615f86a10ed21db41b582f90ad613046aa402d804e0004004833708ce0afc1f58009022a009c000800d066e119c194823904d20afc3a883a900e6088c00190e30e220f5c1f0870b0d421da43b684ad0dc21c7a013c0090002003419b807311ea1c2a010c12b004204b41418da4804335646798d411aa602dc3c4803a802f00f41cf400d8002002419b8094801300041118039063e0c6c18980ed001201b41488393057e00344d9804b07e217642ed842b15c5003601c800100120d7c06b8003016a0c4c00b837f024100260008039063e03b418d80170446000c00482fd06c2003415f839321c21b4c170400d8006002401c836105da0084000831b063e171c2d185dd001a143426984f106d50036001800900720bf400b80fa8013000401c831f06260c6c010801706c20d7c00480d7083e177489780271f66134c1b584f11eb600b40064027801205cc3b5802702b20af414084b90f1237144f285211f3627b201cc0210072052c385404b80da0fc42dd826d0c4e3bdc1fb889d013100e600080390096005c010870b00da0cac1c183f1204a0b9411c404b80020a5401c403d89820daa01cc0210e16005c37981070921008600b800100061c0437d8021083e041c14c8467057d00860108001002e1a8401c80af07e20a6201cc0030e02041c00082230df603b415980170921008614b80008037021c6a2401786c600f4385803d089600e400d80010446000c33b86530096304447888f50f26005c01087530e22086407e404b857e00f422580010446039c01e870b007a112c001801b00720bb400080bb009601841c885d680c30f2c13386a10cee088c228800500c2035c03386bb0d9e1ae4262839f17ca023a033c7510d42194c225863b0db2154c29980eb01de12b40cf843a80c30bc42eb404b8896047c17680bb05320f2c33b826d00c2088c2288005009613dc10c855306e9012e16482f1014e0d5c41d8fc30abe09f4034403d8296000419a832b0de6000c37d867b0d6a112c00d803905da088c05d806300da012c0a28383223a2eec3a883f1220a1dbc31d87210e5e1c5c3968425013e061485f806680730d8c04b80ed0036000411180030072304401e809d035e0c9c11c824d009e053a04ec6270cbe09b411c8021024900f601c8c1100060004111809701da006c36a86d1035e350c19387930472174c2f185e70ef223c4067826b17f206f400f83a5048600cc0b18bd90b0e3bdc2014039812e00e438580d7012e00040018653029e01b430d829901b208e405c8a8307c21aec15f86d90ed21db429985f88073025c00d800100061b5c15f839f0e161b5c3b4876d0d42053c0a8806d05320e1488081c707b60f5c1f5856b007a00e441687b708de172a04cc06d0b761efa04bc01b0002000c37e844b0df6053c03686f3065608e405f82be80370004147801a804f009c679401b8002006c04ac2970e1502460028464811f06942a2853b16d9021e6a082cb1a5d01a677385bd1d91019e14e80671ac212540ec8a7c80cf283c3cf8a0c80371bcc15f844b00061ad400086fb05120a540a7815304c61bcc195833504460fe403480d7098a006c36c80670c45006e001865d003613c40ab406981d2019e7bd82108037160c2ca91048003006c379800080ab0154488406582a202840a740518e9a1a2a016c4b71ea500ae0578bed0b6e0142013cd4105a234ba000c0010006006c37d86f501160afc0138069021a0004013801b000600ac36b83310dfa437c11c4027800600ac36b839f057e1b5400d86f50116000419c86fb0dfa1b6c01380bb055a08f411d90dd07f20c0c22283a100de24cc04f84d3007200f41b5846f038a162c255816b164900ae00d80010662000c37e802d00ca197c015406583ea08e2016c01b0dea022c000833900061bec37e86b5004e00b4110865f088a019c4d7806f0176027c1fa83f9213a2c24694806509a60dac1458079022208440aa407990821354266846f0311019e0a5801a807b05d46cd40399e96367c27a8f48805b000c00d86fd0df6009c15680ba8003000c00d86fb0dfa1ad422580010442197c01683030dae0afc1cf89af088a01bc3f580390b6e120c269403986d600e42608dd0805b0afc00180010cbe00b4027810f07ea0932016c01b00061bec15f800104421ad4225865f135e1114037809f0db213b437e802701760fd41fc909d161234a4093814f1082131c26a816b1c06388c684803d1c3d00ae027812e800300ac001801b0dfa1bec22582bf07f20fbc1fa875d055a01ec09486ef0002089401682c905e21b5c1d087110aba0e7c0378095007216dc3b7872108a200142bf4039813e)) (q (ReplayFast.packedGroup 6 0x25a009c003057e0fdc3d68003057e000c3cf8a2114b6004c00e801b0e421cdc6b08b888037000c00d879f0026007452d8a21086202c41f58b4f0b52074c2f783f5159a00b44408b8902ca33945be858d079e0f8c5ba8b83198e210200eca39000a2a7a009c01300060fdc15f40138f5a000c15f80030f3e006c510801d042e1ee45a7819114b610c405889dd0bde01445c483f5159a0f8c852801316f901464ee80db001900763d68003057e000c00d879f12ee25d400e8b890b661cdc77b81eb08be04441b18599048a07f4107401d80061e7c00d8a2107d62d3c0c88a5b086202c44bb89750bde0fd456686191a1a0034498847d0fee034406f84550d1e2df402883e50da626bc056801d16e9006e3d6879f0036000c5b1405182d2075c0ee81e88037000c15f83f70006024400182bf1b5a1e7c0018a210b52296c02889dd0bda2df436b8975042e006c1fa82b50c8e02bc1f580ad0e96018a028c0030122000c15f80030f3e28846d685ef07d62d3c1fa80bb00a240a466b807b06d61a840f380ac80a302ec5a7897712ea28841b3801d06d6013e3508371015900762c6853f073e1f2c5c1401b8e421cdc5358b88801f006c00280b108622d7a004c165170a23cc5bc4003801e000c0048005182e293a00dca4f08622902004c009080e003c00180051222244c21c83f713ee007451b83f5088628f42198347069e26a441886f3182218ac0528051003629845318a5f00ce299200ec80b0011006e1fa801c801f1eb40014009814e000e007800900060fdc5c54003801e0fa400783f70012296400181d900121dd42f7806b01622d3400783b3076e006c54e8667089a20341e282af08aa07bc068897312e20d7c0c5830b0dae1b445bd8d4317921cd44ed85d3014a15a45c0841d170d006e1d183b711d2002403580b106be1bcc4b9897110921d5c3364003801201ac001400f9822003c039804f003601b2028c697076e0142036ca9b143a295c054801d1709006e02780730036235c5af401b809e287400780730e9a00740568b8500da276400d8a5680db2b245b88083080e2d2c0c8806196e22e1452b806102d2192c5bc404f80e61d34007804f142200740568a1b1432202c4fd8c1713ea074c0c9859d0bde181421c8a1505921dd4333844d078a20340fc844908aa02740b6853f0a8a152c0f780bd0d6601fc071404f80e61d3400785ef003a02b4405804f149228ec5188a5119ae1634852853f14a6268c52a806109c201b2027c80b0bde1d3405580b5017235ac58286f1087e013c5a487d71509013e0508191109e24c4027853f152d02e654680a916b902d655d8a6d158e137c58240ab8bde076405580b516922d140b487b2816b17bc0c883cd0143028409e40ad8d42093a055cac705722ad200ec74d0e6e16cc12282a320320e8c00e40a18b1a2dba00ec8f30ad611dc24b801d144501ce201800f87ce003c00483f51715003e1fa800900d6287c5a680b1064606442188b61079a0ddc004806b01620d944b98971001e1cc439c86a90e121b440c7400f801201ac0588365076a0e8c00786d50d3a01cc03c870508462dcc36d86f103061422007c8e906ca25cc4b88cc10e161c24177869517be1a9407c87110f26161411340098eba00243d5875d0f5211ac055810313b209845bf806b0162184c5af877514ae07642fe896f12d602b45c2854d001e1ffc40180ff10fa2de40d7814b01420d7c1be85c70b562dc2007c75d0f5201ac0588a570c262d7c0ec846b0156040c4ec85fd12de25ac0f78bc901a22de40d7814b1f9a1b5c12d8657001d02b63d4896f12d60422055c06b016210c45af8a5703b2002450e896f12d6353c0848b84801301ac3d580d70f52304460b86f312da25a454d8b5f1696295c0558009035217f40c9844d0eea305c6088395078a199c406880f08aa216436f885521224084213803f016e0dcc05680b507e60c0205ac74704aa0f4a056c7c10f7a20dc3f78a7b02e21c8c3c240098eea295c5a58a9b06be287410880090fea1ffc2818c81212102ae52b8a9b03a630445a58c1716be0d7c379841f0cce203422a8bc90c562de2053c0050645029680385e317c902867e6814d0de60d8466c409d8a9a17d43e240998a9615245b54009889a076c7ce885310ae07fc63c8008812f2f945bf406d8de201b43c88d4a80d70b2403540878b620b1203fc4750fa501e62d883b880e717fc2b6406d8de21792035cc17087101a64498897110e2024580406789ba13f2031c35f0cca11ca030c43906ce12c47e4821e80431c9c01040598eee1032019c45b057600ca027ca95000a28d2025c73f1d160e7471a40459a3239ec1408e328043008420a8b4e80430ba4010403b9aee0e5c6ce4039872e3d1a016ca2101522a7a013d0bd03bd00860828a84803705a42fe81d9079a406c0c8807f1689004e0bf8b74801b05a48748d0c80131d1c57c4003808a2d82000c00100120c74009800100120034039822306520ccc001823909de04e446e834d011a16e400d82bf182242342cc8a00803704e41a683f102720d3411188dd09de0262001c0010012003400983330006006c608806b2119006e0278bf100e60afc1d480bf07d60a32009c0010012003419b822300060ca4199801305da008423382bf0b8e0ea403186a106d6009c01680d70036) (ReplayFast.packedGroup 6 0x22c31980988033403c22f84eb003203240198c0301990266056808905f6000c02a80a101271324032c26507f5011e80780ad015e078422f861101120bec00180550d06065c2dc811709d6022c31986ef0992036411785df19da10ba004c0a7008e019404985a70a920022032c0a5008e0b7405782fb16f2274c0328098808f011c06a80a705ba2de206ac0a7014a022405c82fb0126023c08a814f06820cfc385829908b2004a049c0a505f602bc032c00300aa1c2c3508093057e1de4220404785f602240528013008e02e40018055015e02b406f80dd0a76039422c80e3022a326c06a8065002103960018055002602bc05680dd05f602241a0811501c7038c002849e81c7029c52a40df85ba000c02a8013015e02b41cf80dd810a352a052c6f50de60b7435a80890d8a000c02a80130dde02b437d80a100fe004c0018055057e0244228839f014a0074047809f0b6e15343b787210e2e037429d849e81bb17ec5bf8b8d0ee61e1447380ff03a2074c217845f1535036e7638df307363af206bcd111a59029e04880d7014d035619f8411068501ee00180d500f503660a3800300aa022466f80a081ab1eb400180d50f522caa06ac0d501af000c17f40d580062822065c2111c79031e5af8005149d03162728a1c80e701cc06b405980b2035a017c02f01ad00ce01980d680a3014406b40c3840a035a060c17901ad02a605480d68143028406b4097812e035a05fcd3701ad02f617980d681730c1406b40b581e6035a058c2c9049502be36880d6815b1b5406b401b8592006a03cc0f101ad01ce03c8072804f01e4013403380f200ca055c079026d02a603c83a0814b01e44d740a380f20502050c0790e21027603c810a813701e4511409780f20d72049c07919c5022e03c8bd2810b01e46a1407f80f23e6203ec0790c75018e03c859b084208047c9405b8cb638b2026c04d00b5015603e805500c601fc17f897080ff1ea402a407d8f5a015203dcb29000a291203cc08b0dea129a03acecd1dae0e6c6fa4073844a2222037c13f08964322022c5b50d8e43645f48186805b01140168d13050638fa036cced06820cec33d8383050a008c629406b8bfa00c2016c04504fe09f4690402b80460b6200fc02b182e007a015c02b00d600143d48b60805701b446b801f800a018c15f801f032e184400285bb00de01b41ee879f0002006c03a89dd0d0601cc09b854f005a0dac350802b003a1c4477c873300f100b6002806f00da007c154849f07ba1e7c03a89dd00e61a0c09b81010002006c1af82a7114206d40d68aed073e1b6c016407580da15e400f4073800a01b400f82a9093e150c34181190202117c50485bb10220fc40b783af0bd613a445088a30e4211f40da845507f23bdc301826d01ae05e436d8aed0a560dac24e908680df0fdc00f406b880e01b2033c9e10b0212ea02cc3670fb500ae3a7902e803f00ac00f821700dd00ae02c802b00e60ffa015c067003e0164039806102ce00142f8884100d61fdc3fc8455114a180c81982a71eee035c2a1836b073e127c35085b71f121b5c38c84a30e1a0d940154073803e085c3dc806c80cf007c10b806700df097c036406780b22822016c5b30916232a00fc059005a007c366880b005b01bc02c86110be200142c582bf07ba018c03685a900ce127c039881100d61fe4452903304ba14fc1cf802d06d501ae2d4879f00d501ce002858b00e62822033c00500b228242c581670b5201b403183dd057e01bc2f881130a6a01d41cf807b0f3e01ac3fc8001114a006c81980670a8a0daa03dc39f057e027c1df836b0d4216dc38c892f1906026c3e4407583c2001403183dd091e027c039c79f137a2d3a023c11108be0d02016c4db0aca1224049809b0e5a00b4023406f834607ac036c013000101ae0028b2d160e2d3a033c3670d420074388870c80c71e7c4ba4061800a162a02cc0030001014e14b837480a31e040d9404f8b72028a016c5b71ac900763a5806e8037000c21e4013800610da007c629044d003608d808b208500262a289d08007004c006800900060014534400d8012004c0018b8c8013002400182be80130fdc004800308a100260098003000a17f450e83eb1696006c420800d1536074c1b6838d210a00241de400d800a000c00d884100260fac5a58a1d003a2d7c00780db042e001450e8b4b032225bc4b583f5001a2e142d981eb08be2f442cc8027023602b412283b500a62dfc5b881a716f214e46c3401d80060074390873714d6027a00ec1d9032217f4002801300060fd405d807d079a406c5c281650b6623cc2b58b7908fa2f2406e8803100a1fe44438d3d18422dc48078b7e803700140098a1d07d62d2c0c887490bfa1dcc001801b1536074c1b69017210a02141de880d101e2e1436d816508aa215447981ef16f2037c06b800f07a610c41b383c504a611b434f401b876e004c002801b16be25bc4b581eb08be04441b185870b323bdc3b781fd0d32083a00dc005002628741f58b4b032225bc4b58003080e0764227843906ce00741fa80bb079a2e14088807510f21fd43ff902102ca23cc00d8b78803b101c21c81d90bfa1dcc00187210e6e0f0404f81690c9a223444b863710ae2024476805903e206343c2401b809e2dc42d6808300c206c42d981650ad6231c23e85d1097a))) (q (q (ReplayFast.packedGroup 6 0x4c20789d7082e106c1f88009006a006c00385bb000623dc00b8057002a01dc28288cb00f2142c3f084910702070c6258c3d02662f0200bc01b0026105c01a800711ee1a842dd8ef7081e000c1f88ced00aa005c46d81f7117605dc0bd8f6b0b9a1d2c02981b70676102c04e804a802f006c0098417006a001c47b801709da01e405a8013081e275c24880030036105c01a800711ee07cc35083f119da002420383f900f602ec228836b013e02040b78039011a00dc1098c15007d00e66808d031a1e08b41f640178006006c0098417006a001c47b81f30d4216ec77b840f13ae0fc41fc807b002e322c06186f500da00e4048808f073d005e03d80bb08a2027c00b816f1c2638141388df8806b006c003801307f216ec03d80031fda1b1c05e8045081e275c05d84511dee017424880590a2a012401a8825061215ac04f801702de384c68582771c0901261f883f90b76000c024826d0046315202ec013008a103c4eb801b017a0fe47f680bb000e000c363805c80cf14b438440458b76006c1fc8007008a00d400186c71fda0c242b585150c01011600180550b76026c04884511dee006c05e800700260fe403d8045013e05bc01a86591b921a8403f836b209a01f40208069073e019c250406989c611ea01ac01b017a00d2032c07b02de11fc0348a8a80bb000c38685150d4220941cf8c4d06d5016e7178e4b0732396a028c05b1861006600e801901b609e40284019803209fc138805c80c7346c689805f8732349a02ece071dfa0e6c78b405b98b20e6462040519de237f41cd8eda809f27d400f8a1c807700ec03d404d81ae34446a8839d1a0d00ee053803a809701c4830403b939a00ec4d689d90f521ed44ed89cf20462102023c0030189010e0218000807b00f456440438036051a020c0af00a100fe155805c807b007c51d403b93b2007c4d14035800e1c32019c07f00e610ba014c5730edd009e13788bf03860fea012c2ad00690086109800a803b01d400cc0191c1e0e6470c4019872e148a006c1c70017012c2e08df0800f0b740034009800610640b0838a800f0024005800300aa02b4003800d0df61bcc22287170e36006403d82bf073e00743b785b7092600f47158eed073a3d9a00cc007015a000c02a800d088a1c5c37986fb02ba0afc62a801d0065003617d8089000e0064013863300060034458802501860254060401987ae0f5419e400d800e009c38d871d001a00643c980208033006400380270e361c743cd82be8043103c2364019800e009c38e88310e2e18cc00680090112002c05c82fb00f60084203840f01860fe41088018804f001c056800d01120bec00180550142010c01384c906820364135867f0cfa099467683fb07fa3dac1c780d30b7600a40af822f0b9a183408e804f1956016c3b7403998d630a41ce8ce6804300842368f651c520e747754035917e02ea003c00d00120bec01a8039007608fc0098407001a0024044800b0172000c28d80070386032c0c28e671b0e3a842ab889f008219444198faf1f6a075411a84851d5209bc25782b6800f002400580b905f6001c41a8e3d1d420a7c13e8651014e0d6201dc51b1cf100e6004800b05f601ec01c804d1da500e600580090026101c01a800d011202e401c8d951d9637ec05b889f007e20dc7e18fbb107638f402380e1000a0d5a01cc00900f6101c05680af011202e400180550076018c1cb8f1d113e20cc7d7805f0071018e20380ad015e002404482fb00060154706889f10663ebc05f805f8df61da406e82be809b3cb41cb8e14808f047c0968215038e001a01cc2fb00f6075401c80be806b000c02a8035008e0afc054869101421c7c3bf8012808f00d4056800300aa011c05080130006015403f904d057d011e17d90d6806b02b4057800300aa23a404281bf002500ce2dd8184804f19c433b833c803301ec0658e671cf2361c6f5889f073a20cc7578faf0ed20754754400d81720bec0068019022220a200cc00d032e00640138493001602e400180550066004c30080cd0aee0aa408b81c1008e028c01a805e808f078430885551a6a1adc20d8860806b0034009837f0aed00ce22f8012801b009c01980130112000c22f81e1001a33bc32d8e2d0efe10ba019c08905f6000c02a801308be07840f580cd012e0684009845f068235a419d82950705009e009854f0032184404482fb0006015422f81e1004e1a0c0cb82a90b6a046402686330efe12b47f0842e804f078422f808905f6000c02a815b039e06742c380ad004e434c886842f0e2a024c03f402788be07840ad81a1033a073c04480b905f6000c02a85d10ba610bc886800d06820cec10480cd019e0e0c037814e801b117c0ce81e1039e056c20380090112002c05c800300aa080400680351d5e399c6c38e3d0c9e02dc15888331f5e0fec1378d30803300cc2d8854f0026078422f861101120bec001805500321a0c0cb80ab008e174c217804d070e0e24013404d815a05f4050402780aa028c8868086803302b405785b10a9e004c0f0845f0c22022405c82fb000601540ad81cf033a165c2cc81a1003201942e9842f221a01340438063004d01362d8804d030101960f0861100aa022c34986ef00ca1a02019c01303c2117c30882fb0006015430080af015a011c0ad81cf033a161c2cb81a10032) (ReplayFast.packedGroup 4 0x26c34c86a108a2024403f836b209a003c01d82130102014402d81c3177e014a007c00300aa01f4020807306d601fc00386e311ee034403c839f0bfa023c032809f088a003a005c015001a002401a801b000e0fc41fc85bb0006015403d8767002e002c0dd81c7009a008400e801900221b84371904d0d3211ca010c00907f216ec0018055013602ea00ec07b04ee1b8c00e401981b600641ce83971dfd006670483991c01005e010807a802b0034004801b002616ec001805503c23bdc34c807f209a117c019400d8b76126400680150386135a00ac3f907e200d4004800300521d3c3a6801700f60084004803507e2000c1fc80290e9a02ec3a780130d06010c6458014801b0fc400183f900521d3405d803500121d3c00b849100f60dac0408019001a013200cc3f100060fe4014874d006a00243a78017092202ec1b5808100f607040e18062802f006c003801301761b8c00a8ad1005e3334016401580f6000c0138018801300d400d800700260fc41fc85bb0006103c4eb8015005231543a7802304da002400b86e30e19005e015802480130fe41f88003002a00a43a785bb18aa008c13685910026103c4eb8417001200d400d8007002e00dc818802f0182010c37a8ae900d900de1bf80258086009200bc01b000e016200ac0430d42)) (q (ReplayFast.packedGroup 3 0x22641018b7e80170024002809108a2007c001807b00162e142fb800d00262c44023400d807a007c0278217108200c41fd81d90019002e048800508a2007c00483ef008d00162288005001201ec00d800700220054007800b108201641b585ad1391005600480608023006c00386a306b61c32006c7b9018d002e04880bb08a2003c2c581d300d50026004800b001a006c003802f0025003e0488352801b00243b4801b000e0874386400b87f2000c33180b108ba001c1208009804200340058009006a07040e1801b000e01ec059827300be346a006c021001600540068009006a004c00d83f10b76000c02a807b1dee) (ReplayFast.packedGroup 2 0x1000a000c15f8005982e004a001c091000a001c0018009042e004c3dc801107f5001e0028007003e1142003c01300120014027800b14ae004401e801b0dc6001c3ed8b71010601ec0b386110bfa406c0d585c50fea00345a58751034635a40338206801b16b45c681910e92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29380 : (runProg 6 (evenMask 217) (s29380,get4 s29380 0) p29380).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h87 h92 h96 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29380 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z755,Z4946,Z755,Z755⟩,⟨(R u92 Z1463 92),(R Z6108 u16 16),(R u92 Z1463 92),(R u92 Z1463 92)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z7204,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨Z160,Z3661,Z160,Z160⟩,⟨Z1005,(R Z5242 u112 112),Z1005,Z1005⟩,⟨Z1748,(R Z6380 u104 104),Z1748,Z1748⟩,⟨Z2626,(R Z7341 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z300,(R Z4082 u96 96),Z300,Z300⟩,⟨Z1139,(R Z5465 u96 96),Z1139,Z1139⟩,⟨Z1967,Z6749,Z1967,Z1967⟩,⟨(R u120 Z2879 120),(R Z7531 u30 30),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z506 u78 78),Z4620,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1281,(R Z5771 u96 96),Z1281,Z1281⟩,⟨(R u107 Z2227 107),(R (R Z6923 u16 16) u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3498,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5020 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1506,Z6188,Z1506,Z1506⟩,⟨(R u49 Z2499 49),(R (R Z7259 u30 30) u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z184,Z3758,Z184,Z184⟩,⟨(R u92 Z1029 92),(R Z5298 u112 112),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u43 Z1802 43),Z6434,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u120 Z2671 120),(R (R Z7377 u16 16) u104 104),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z354,Z4252,Z354,Z354⟩,⟨(R u87 Z1182 87),(R Z5608 u96 96),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2006,(R Z6774 u16 16),Z2006,Z2006⟩,⟨Z2946,(R Z7598 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z556 107),Z4750,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5818 u112 112),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u43 Z2245 43),(R Z7002 u30 30),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z925,(R (R Z5097 u78 78) u112 112),Z925,Z925⟩,⟨Z1573,(R Z6252 u16 16),Z1573,Z1573⟩,⟨(R u49 Z2524 49),(R Z7303 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3810,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1077,(R Z5373 u96 96),Z1077,Z1077⟩,⟨Z1863,Z6488,Z1863,Z1863⟩,⟨(R u113 Z2726 113),(R Z7405 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z385,(R Z4450 u112 112),Z385,Z385⟩,⟨(R u87 Z1198 87),Z5660,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2056,(R Z6809 u30 30),Z2056,Z2056⟩,⟨(R Z2997 u126 126),(R Z7700 u30 30),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u92 Z603 92),Z4805,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1351,(R Z5968 u16 16),Z1351,Z1351⟩,⟨(R u45 Z2300 45),(R Z7066 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3325⟩⟩,⟨⟨⟨Z88,Z3612,Z88,Z88⟩,⟨(R u87 Z967 87),(R (R Z5167 u78 78) u112 112),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1613 87),Z6304,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2556 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z268,Z3862,Z268,Z268⟩,⟨Z1123,(R Z5403 u112 112),Z1123,Z1123⟩,⟨(R u109 Z1918 109),Z6640,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R Z7455 u30 30) u104 104),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4556 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u120 (R u87 Z1234 87) 120),(R Z5714 u96 96),(R u120 (R u87 Z1234 87) 120),(R u120 (R u87 Z1234 87) 120)⟩,⟨Z2199,(R Z6857 u104 104),Z2199,Z2199⟩,⟨(R Z3076 u28 28),(R Z7787 u30 30),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u109 Z660 109),Z4870,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1394 92),(R Z6040 u16 16),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2324 109),(R Z7176 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3458,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z774,(R Z4956 u96 96),Z774,Z774⟩,⟨Z1477,Z6124,Z1477,Z1477⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7213,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z165,Z3680,Z165,Z165⟩,⟨(R u92 Z1017 92),Z5255,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1768,Z6402,Z1768,Z1768⟩,⟨(R Z2650 u56 56),(R Z7350 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u87 Z329 87),Z4120,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1143,(R Z5470 u96 96),Z1143,Z1143⟩,⟨Z1986,(R Z6755 u30 30),Z1986,Z1986⟩,⟨(R (R u120 (R Z2890 u104 104) 120) u128 128),(R Z7535 u30 30),(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (R u120 (R Z2890 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4656 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1299,(R Z5778 u96 96),Z1299,Z1299⟩,⟨(R u107 Z2232 107),(R Z6927 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,(R Z5042 u112 112),Z883,Z883⟩,⟨Z1515,(R Z6212 u104 104),Z1515,Z1515⟩,⟨(R u113 Z2507 113),(R Z7266 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z189,Z3763,Z189,Z189⟩,⟨(R u92 Z1033 92),(R Z5322 u112 112),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u107 Z1827 107),Z6442,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2678,(R (R Z7383 u16 16) u104 104),Z2678,Z2678⟩⟩,⟨⟨Z360,(R Z4294 u112 112),Z360,Z360⟩,⟨(R u87 Z1186 87),(R (R Z5612 u96 96) u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2020,Z6779,Z2020,Z2020⟩,⟨(R u62 Z2965 62),(R Z7602 u30 30),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z565,(R (R Z4763 u78 78) u112 112),Z565,Z565⟩,⟨(R u92 Z1337 92),(R Z5831 u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2249 43),(R Z7006 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3559,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z930,(R (R Z5128 u78 78) u96 96),Z930,Z930⟩,⟨Z1579,(R Z6264 u16 16),Z1579,Z1579⟩,⟨(R u49 Z2528 49),(R Z7308 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3818,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R (R Z5377 u96 96) u112 112),Z1095,Z1095⟩,⟨Z1877,(R Z6574 u30 30),Z1877,Z1877⟩,⟨(R u62 Z2751 62),(R Z7414 u30 30),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z393,(R Z4474 u96 96),Z393,Z393⟩,⟨Z1212,(R Z5666 u96 96),Z1212,Z1212⟩,⟨Z2064,(R Z6823 u104 104),Z2064,Z2064⟩,⟨(R u43 Z3018 43),(R Z7769 u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z609,Z4830,Z609,Z609⟩,⟨Z1360,Z5980,Z1360,Z1360⟩,⟨(R u45 Z2311 45),Z7090,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z980 87),(R (R Z5186 u78 78) u112 112),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1617,Z6320,Z1617,Z1617⟩,⟨(R u49 Z2576 49),(R Z7327 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z276,Z3874,Z276,Z276⟩,⟨Z1127,Z5416,Z1127,Z1127⟩,⟨(R u109 Z1931 109),Z6676,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z7459 u30 30),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z472,(R (R Z4569 u96 96) u112 112),Z472,Z472⟩,⟨(R u120 Z1246 120),(R Z5746 u112 112),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2204,(R Z6871 u104 104),Z2204,Z2204⟩,(R u92 Z3093 92)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4882,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u92 Z1442 92),Z6052,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2328 109),(R Z7181 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3464,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z4992 u96 96),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1494,Z6156,Z1494,Z1494⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7229 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z173,Z3710,Z173,Z173⟩,⟨Z1021,Z5265,Z1021,Z1021⟩,⟨Z1775,(R Z6416 u30 30),Z1775,Z1775⟩,⟨(R u120 Z2659 120),(R (R (R Z7364 u16 16) u30 30) u104 104),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4170 u78 78) u112 112),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1147,Z5493,Z1147,Z1147⟩,⟨(R Z1990 u104 104),Z6762,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u49 Z2902 49),Z7549,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4698 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1305,Z5790,Z1305,Z1305⟩,⟨(R u107 Z2236 107),(R Z6937 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z904,(R Z5061 u78 78),Z904,Z904⟩,⟨Z1550,(R Z6236 u16 16),Z1550,Z1550⟩,⟨(R u113 Z2511 113),(R Z7294 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z193,Z3769,Z193,Z193⟩,⟨(R Z1063 u23 23),(R Z5347 u112 112),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1848,(R Z6460 u30 30),Z1848,Z1848⟩,⟨(R u49 Z2694 49),(R Z7388 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z369,(R Z4332 u96 96),Z369,Z369⟩,⟨(R u87 Z1190 87),Z5619,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2044 u104 104),Z6786,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2982,(R Z7652 u30 30),Z2982,Z2982⟩⟩,⟨⟨(R Z589 u28 28),(R Z4789 u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1342,(R Z5854 u112 112),Z1342,Z1342⟩,⟨(R u107 Z2270 107),(R Z7053 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,(R (R Z5148 u78 78) u96 96),Z934,Z934⟩,⟨Z1588,(R Z6278 u16 16),Z1588,Z1588⟩,⟨(R u49 Z2532 49),(R Z7313 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z3825,Z247,Z247⟩,⟨Z1101,Z5383,Z1101,Z1101⟩,⟨(R Z1885 u104 104),(R Z6588 u30 30),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u120 Z2764 120),Z7426,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z403 u104 104),Z4512,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1222 u23 23),(R Z5693 u112 112),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6837,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3035 107),(R Z7774 u30 30),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z618,(R Z4859 u96 96),Z618,Z618⟩,⟨(R Z1383 u28 28),Z6000,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2315 109),(R Z7138 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z990,Z5207,Z990,Z990⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z6340,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2602 113),(R Z7332 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z289,Z3880,Z289,Z289⟩,⟨Z1131,(R Z5438 u112 112),Z1131,Z1131⟩,⟨Z1949,(R Z6715 u16 16),Z1949,Z1949⟩,⟨(R u120 Z2821 120),Z7481,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z483,(R Z4578 u96 96),Z483,Z483⟩,⟨Z1260,(R (R Z5756 u96 96) u112 112),Z1260,Z1260⟩,⟨(R u43 Z2213 43),Z6902,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3105⟩,⟨⟨(R Z696 u30 30),(R Z4895 u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u92 Z1449 92),(R Z6068 u30 30),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u45 Z2333 45),(R Z7186 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5012 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1498,Z6180,Z1498,Z1498⟩,⟨(R u49 Z2492 49),Z7236,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z179,Z3716,Z179,Z179⟩,⟨Z1025,(R Z5271 u96 96),Z1025,Z1025⟩,⟨Z1781,(R Z6426 u104 104),Z1781,Z1781⟩,⟨(R u120 Z2665 120),(R (R Z7368 u16 16) u30 30),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4214 u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1178 87),(R Z5588 u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1994,(R Z6767 u16 16),Z1994,Z1994⟩,⟨(R u113 Z2930 113),Z7564,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4707 u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1316,(R Z5802 u112 112),Z1316,Z1316⟩,⟨(R u107 Z2240 107),(R Z6962 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,(R Z5072 u78 78),Z908,Z908⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R Z6244 u16 16),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2518 113),(R Z7299 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1068 u23 23),Z5362,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1856,(R Z6472 u104 104),Z1856,Z1856⟩,⟨(R u113 Z2713 113),Z7398,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z380,(R Z4350 u112 112),Z380,Z380⟩,⟨(R u87 Z1194 87),(R Z5646 u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2050,Z6794,Z2050,Z2050⟩,⟨Z2992,(R Z7656 u30 30),Z2992,Z2992⟩⟩,⟨⟨Z596,(R Z4794 u112 112),Z596,Z596⟩,⟨(R u92 Z1347 92),Z5956,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2277 107),(R (R Z7059 u16 16) u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z958 u23 23),(R (R Z5154 u78 78) u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1609 87),(R Z6288 u16 16),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2552 113),(R Z7317 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z257,Z3848,Z257,Z257⟩,⟨Z1108,(R Z5392 u112 112),Z1108,Z1108⟩,⟨(R Z1889 u104 104),Z6612,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R Z2785 u126 126),(R Z7435 u30 30),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4524,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1227 u56 56),(R Z5709 u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2175,(R Z6851 u30 30),Z2175,Z2175⟩,⟨(R u107 Z3044 107),(R Z7780 u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4863 u96 96) u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1390 92),Z6016,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2320 109),(R Z7142 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z996,Z5221,Z996,Z996⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6356,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7337 u16 16) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z296,(R Z4012 u96 96),Z296,Z296⟩,⟨Z1135,(R Z5454 u96 96),Z1135,Z1135⟩,⟨Z1959,(R Z6732 u16 16),Z1959,Z1959⟩,⟨(R u87 Z2833 87),Z7507,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z495,Z4592,Z495,Z495⟩,⟨Z1276,(R (R Z5763 u96 96) u112 112),Z1276,Z1276⟩,⟨(R u43 Z2223 43),(R Z6917 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z747 u16 16),(R Z4918 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1459 92),Z6084,(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7195,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3454,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z758,(R Z4947 u112 112),Z758,Z758⟩,⟨(R (R u92 Z1464 92) u96 96),Z6112,(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨Z2382,(R Z7206 u30 30),Z2382,Z2382⟩⟩,⟨⟨Z161,Z3671,Z161,Z161⟩,⟨Z1008,Z5247,Z1008,Z1008⟩,⟨Z1754,Z6384,Z1754,Z1754⟩,⟨Z2628,(R (R Z7344 u16 16) u30 30),Z2628,Z2628⟩⟩,⟨⟨Z309,(R Z4084 u96 96),Z309,Z309⟩,⟨Z1140,(R Z5466 u96 96),Z1140,Z1140⟩,⟨Z1975,Z6751,Z1975,Z1975⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z7532 u30 30),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),Z4624,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1286,(R Z5773 u96 96),Z1286,Z1286⟩,⟨(R u107 Z2228 107),(R Z6924 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5023,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1507,(R Z6198 u30 30),Z1507,Z1507⟩,⟨(R u49 Z2500 49),(R Z7260 u30 30),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z185,Z3759,Z185,Z185⟩,⟨(R u92 Z1030 92),(R Z5304 u112 112),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u107 Z1815 107),Z6436,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2672 120),(R Z7379 u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z356,Z4272,Z356,Z356⟩,⟨(R u87 Z1183 87),(R Z5609 u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2012,(R Z6775 u16 16),Z2012,Z2012⟩,⟨(R u62 Z2958 62),(R (R Z7599 u30 30) u104 104),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4758 u78 78) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1334 92),Z5820,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u43 Z2246 43),(R (R Z7003 u30 30) u104 104),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3553,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R (R Z5117 u78 78) u96 96),Z926,Z926⟩,⟨Z1575,(R (R Z6257 u16 16) u30 30),Z1575,Z1575⟩,⟨(R u49 Z2525 49),(R Z7304 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1082 87),(R Z5374 u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1866,Z6504,Z1866,Z1866⟩,⟨Z2731,Z7406,Z2731,Z2731⟩⟩,⟨⟨Z387,(R Z4452 u112 112),Z387,Z387⟩,⟨(R u87 Z1199 87),Z5662,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2058,(R Z6812 u104 104),Z2058,Z2058⟩,⟨(R Z2998 u126 126),(R Z7702 u30 30),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u92 Z605 92),Z4810,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1352,Z5972,Z1352,Z1352⟩,⟨(R u45 Z2301 45),Z7068,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z968 87),(R (R Z5173 u78 78) u112 112),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1614,Z6308,Z1614,Z1614⟩,⟨(R u113 Z2557 113),(R Z7324 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z270,Z3866,Z270,Z270⟩,⟨Z1124,Z5407,Z1124,Z1124⟩,⟨(R u109 Z1924 109),(R Z6656 u104 104),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z7456 u30 30),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z455,(R Z4560 u96 96),Z455,Z455⟩,⟨(R u120 (R u87 Z1237 87) 120),(R Z5716 u96 96),(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨Z2201,(R Z6863 u104 104),Z2201,Z2201⟩,⟨Z3080,(R Z7788 u30 30),Z3080,Z3080⟩⟩,⟨⟨(R u109 Z663 109),(R Z4871 u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1395 92),Z6044,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2325 109),(R Z7177 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z775,(R Z4981 u96 96),Z775,Z775⟩,⟨(R Z1489 u30 30),Z6128,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7218 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z166,Z3684,Z166,Z166⟩,⟨Z1018,Z5257,Z1018,Z1018⟩,⟨Z1771,Z6404,Z1771,Z1771⟩,⟨(R Z2651 u56 56),(R Z7351 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z330,(R Z4148 u78 78),Z330,Z330⟩,⟨Z1144,(R Z5472 u96 96),Z1144,Z1144⟩,⟨Z1987,Z6757,Z1987,Z1987⟩,⟨(R (R u120 (R Z2891 u104 104) 120) u128 128),(R Z7536 u30 30),(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4674 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1301,(R (R Z5780 u96 96) u112 112),Z1301,Z1301⟩,⟨(R u107 Z2233 107),(R Z6928 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,Z5044,Z894,Z894⟩,⟨Z1516,Z6216,Z1516,Z1516⟩,⟨(R u113 Z2508 113),(R Z7272 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z190,Z3764,Z190,Z190⟩,⟨(R u92 Z1035 92),(R Z5342 u96 96),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u107 Z1828 107),Z6444,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2681,(R (R Z7384 u16 16) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z363,(R Z4296 u112 112),Z363,Z363⟩,⟨(R u87 Z1187 87),(R Z5614 u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2021,Z6781,Z2021,Z2021⟩,⟨Z2970,(R Z7634 u30 30),Z2970,Z2970⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4769,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1338,(R Z5844 u112 112),Z1338,Z1338⟩,⟨(R u43 Z2250 43),(R Z7007 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3560,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,(R (R Z5133 u78 78) u112 112),Z931,Z931⟩,⟨Z1582,(R (R Z6270 u16 16) u104 104),Z1582,Z1582⟩,⟨(R u49 Z2529 49),(R Z7309 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3820,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1096,(R Z5379 u96 96),Z1096,Z1096⟩,⟨Z1879,(R Z6576 u30 30),Z1879,Z1879⟩,⟨(R u62 Z2754 62),(R Z7417 u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z396,(R Z4476 u96 96),Z396,Z396⟩,⟨Z1213,(R (R Z5667 u96 96) u112 112),Z1213,Z1213⟩,⟨Z2067,Z6824,Z2067,Z2067⟩,⟨(R u107 Z3028 107),(R (R Z7770 u30 30) u104 104),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4833 u112 112),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1371,Z5984,Z1371,Z1371⟩,⟨(R u45 Z2312 45),Z7092,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z981 87),Z5197,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u87 Z1618 87),(R Z6328 u104 104),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2579 49),(R Z7328 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z277,Z3875,Z277,Z277⟩,⟨Z1128,Z5432,Z1128,Z1128⟩,⟨Z1939,Z6684,Z1939,Z1939⟩,⟨(R u120 Z2818 120),(R Z7462 u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z475,(R (R Z4570 u96 96) u112 112),Z475,Z475⟩,⟨Z1254,(R Z5753 u96 96),Z1254,Z1254⟩,⟨Z2205,(R Z6872 u104 104),Z2205,Z2205⟩,(R u92 Z3094 92)⟩,⟨⟨(R Z693 u16 16),(R Z4884 u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1443 92),Z6056,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u45 Z2330 45),(R (R Z7182 u16 16) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3465,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z4997 u112 112),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1495,(R Z6170 u16 16),Z1495,Z1495⟩,⟨(R Z2457 u16 16),Z7231,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z174,Z3712,Z174,Z174⟩,⟨Z1022,Z5267,Z1022,Z1022⟩,⟨Z1778,Z6420,Z1778,Z1778⟩,⟨(R u120 Z2660 120),(R (R Z7365 u16 16) u30 30),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z335,(R (R Z4172 u78 78) u112 112),Z335,Z335⟩,⟨(R u87 Z1175 87),(R Z5500 u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1991 u104 104),(R Z6764 u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u113 Z2921 113),(R Z7552 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4700 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1306,(R Z5791 u112 112),Z1306,Z1306⟩,⟨(R u107 Z2237 107),Z6939,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z905,(R (R Z5063 u78 78) u96 96),Z905,Z905⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z6238 u16 16),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2512 113),(R Z7295 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z194,Z3773,Z194,Z194⟩,⟨(R Z1064 u23 23),Z5351,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1849,Z6464,Z1849,Z1849⟩,⟨(R u49 Z2700 49),(R Z7392 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z372,Z4337,Z372,Z372⟩,⟨(R u87 Z1191 87),Z5626,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2046 u104 104),(R Z6787 u104 104),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2986,(R Z7653 u30 30),Z2986,Z2986⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4791,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1344 92),(R Z5856 u112 112),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u107 Z2271 107),(R Z7055 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,(R (R Z5149 u78 78) u96 96),Z936,Z936⟩,⟨Z1591,(R Z6280 u16 16),Z1591,Z1591⟩,⟨(R u113 Z2549 113),(R (R Z7314 u16 16) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z251,Z3830,Z251,Z251⟩,⟨Z1102,Z5384,Z1102,Z1102⟩,⟨(R Z1886 u104 104),(R Z6592 u30 30),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 Z2772 120),(R Z7428 u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z404 u104 104),(R Z4514 u96 96),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5699 u112 112),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6848 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3037 107),(R (R Z7776 u30 30) u104 104),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4860 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1385 u28 28),(R Z6006 u104 104),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2316 109),(R (R Z7139 u30 30) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,Z5211,Z992,Z992⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6344,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨Z1132,Z5442,Z1132,Z1132⟩,⟨Z1955,(R Z6722 u30 30),Z1955,Z1955⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7492 u30 30),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z484,(R Z4580 u96 96),Z484,Z484⟩,⟨Z1266,(R Z5758 u96 96),Z1266,Z1266⟩,⟨(R u43 Z2214 43),(R Z6908 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4897 u112 112),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u92 Z1453 92),Z6070,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 Z2334 45),Z7188,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5015 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1499,Z6182,Z1499,Z1499⟩,⟨(R u49 Z2493 49),(R Z7239 u30 30),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z180,Z3733,Z180,Z180⟩,⟨(R u92 Z1026 92),(R (R Z5272 u96 96) u112 112),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1782,(R Z6428 u104 104),Z1782,Z1782⟩,⟨(R u120 Z2666 120),(R Z7370 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4216 u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1179 87),(R Z5593 u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1995 u104 104),(R Z6768 u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u113 Z2934 113),(R Z7569 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4708 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1317,Z5806,Z1317,Z1317⟩,⟨(R u107 Z2241 107),(R Z6973 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,(R (R Z5078 u78 78) u96 96),Z920,Z920⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z6246 u16 16),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u113 Z2521 113),(R Z7300 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3795,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1070 87),(R Z5363 u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1858,Z6476,Z1858,Z1858⟩,⟨(R u113 Z2714 113),Z7399,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z381,(R Z4352 u112 112),Z381,Z381⟩,⟨(R u87 Z1195 87),Z5651,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2051,(R Z6797 u30 30),Z2051,Z2051⟩,⟨(R Z2994 u126 126),(R Z7657 u30 30),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u92 Z597 92),Z4798,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1348 92),Z5960,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2278 107),(R Z7060 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z959 u23 23),(R (R Z5156 u78 78) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1610,Z6296,Z1610,Z1610⟩,⟨(R u113 Z2553 113),(R Z7318 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z261,Z3849,Z261,Z261⟩,⟨Z1111,Z5396,Z1111,Z1111⟩,⟨Z1890,Z6616,Z1890,Z1890⟩,⟨Z2787,Z7439,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z437 65),Z4532,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1228 87),(R Z5710 u96 96),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2176,(R Z6852 u30 30),Z2176,Z2176⟩,⟨Z3047,(R (R Z7782 u30 30) u104 104),Z3047,Z3047⟩⟩,⟨⟨(R u45 Z634 45),(R Z4865 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1391 92),Z6024,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2321 109),(R Z7173 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3378⟩⟩,⟨⟨⟨Z141,Z3653,Z141,Z141⟩,⟨Z999,Z5235,Z999,Z999⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6360,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2614 113),(R Z7338 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4030 u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1136,(R Z5459 u112 112),Z1136,Z1136⟩,⟨Z1962,(R Z6739 u30 30),Z1962,Z1962⟩,⟨(R u120 Z2867 120),(R Z7513 u30 30),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z500,Z4596,Z500,Z500⟩,⟨Z1278,(R Z5765 u96 96),Z1278,Z1278⟩,⟨(R u43 Z2224 43),(R Z6918 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z748 u16 16),(R Z4927 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u92 Z1460 92) u96 96),Z6088,(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u45 Z2338 45),(R Z7196 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3455,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z772,Z4951,Z772,Z772⟩,⟨(R (R u92 Z1465 92) u96 96),Z6118,(R (R u92 Z1465 92) u96 96),(R (R u92 Z1465 92) u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7208,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z162,Z3672,Z162,Z162⟩,⟨(R Z1014 u28 28),(R Z5248 u96 96),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1755,Z6388,Z1755,Z1755⟩,⟨Z2648,(R Z7348 u16 16),Z2648,Z2648⟩⟩,⟨⟨(R Z321 u23 23),(R Z4102 u112 112),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1141,(R Z5467 u96 96),Z1141,Z1141⟩,⟨Z1976,Z6752,Z1976,Z1976⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z7533 u30 30) u104 104),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4632 u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1287,(R (R Z5774 u96 96) u112 112),Z1287,Z1287⟩,⟨(R u107 Z2229 107),(R Z6925 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5024 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1513,(R Z6200 u30 30),Z1513,Z1513⟩,⟨(R u49 Z2505 49),(R Z7262 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z186,Z3760,Z186,Z186⟩,⟨Z1031,(R Z5306 u112 112),Z1031,Z1031⟩,⟨(R u107 Z1818 107),Z6438,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2673 120),(R Z7380 u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z357,(R Z4274 u96 96),Z357,Z357⟩,⟨(R u87 Z1184 87),(R Z5610 u96 96),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2017,(R Z6776 u16 16),Z2017,Z2017⟩,⟨(R u62 Z2959 62),(R Z7600 u30 30),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4760 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1335 92),(R Z5823 u112 112),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2247 43),(R Z7004 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3555,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,(R (R Z5122 u78 78) u112 112),Z927,Z927⟩,⟨Z1576,(R (R Z6259 u16 16) u30 30),Z1576,Z1576⟩,⟨(R u49 Z2526 49),(R Z7305 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3816,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1083 87),(R Z5375 u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1867,Z6520,Z1867,Z1867⟩,⟨Z2734,Z7408,Z2734,Z2734⟩⟩,⟨⟨Z390,Z4468,Z390,Z390⟩,⟨(R u87 Z1200 87),(R Z5663 u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2060,(R Z6820 u30 30),Z2060,Z2060⟩,⟨Z2999,(R Z7703 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u92 Z607 92),Z4812,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1353,Z5976,Z1353,Z1353⟩,⟨(R u45 Z2308 45),(R Z7073 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z969 87),(R (R Z5178 u78 78) u112 112),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u87 Z1615 87),(R Z6314 u30 30),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2558 113),(R Z7325 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z272,Z3868,Z272,Z272⟩,⟨Z1125,(R Z5409 u112 112),Z1125,Z1125⟩,⟨(R u109 Z1925 109),(R Z6664 u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2815 120),(R Z7457 u30 30),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z459,(R Z4564 u96 96),Z459,Z459⟩,⟨(R u120 Z1240 120),(R Z5738 u112 112),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2202,(R Z6869 u104 104),Z2202,Z2202⟩,⟨(R u92 Z3082 92),(R Z7806 u104 104),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u109 Z664 109),Z4875,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1412,Z6048,Z1412,Z1412⟩,⟨(R u109 Z2326 109),(R (R Z7179 u16 16) u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3462,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z776,(R Z4986 u112 112),Z776,Z776⟩,⟨(R Z1490 u30 30),(R Z6136 u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7221 u104 104),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z167,Z3707,Z167,Z167⟩,⟨Z1019,(R Z5258 u96 96),Z1019,Z1019⟩,⟨Z1772,Z6406,Z1772,Z1772⟩,⟨(R Z2653 u56 56),(R (R Z7362 u16 16) u30 30),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4150 u78 78) u96 96),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1145,Z5473,Z1145,Z1145⟩,⟨Z1988,(R Z6758 u104 104),Z1988,Z1988⟩,⟨(R (R u120 (R Z2892 u104 104) 120) u128 128),(R Z7537 u30 30),(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩⟩,⟨⟨Z512,(R Z4676 u112 112),Z512,Z512⟩,⟨Z1302,(R (R Z5782 u96 96) u112 112),Z1302,Z1302⟩,⟨(R u107 Z2234 107),(R Z6929 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3250⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3512,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z898,(R Z5048 u112 112),Z898,Z898⟩,⟨Z1517,Z6220,Z1517,Z1517⟩,⟨(R u113 Z2509 113),(R Z7278 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z191,Z3765,Z191,Z191⟩,⟨Z1038,Z5344,Z1038,Z1038⟩,⟨Z1833,Z6452,Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R (R Z7385 u16 16) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z365,Z4312,Z365,Z365⟩,⟨(R u87 Z1188 87),(R Z5616 u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2041,Z6782,Z2041,Z2041⟩,⟨Z2975,(R Z7637 u104 104),Z2975,Z2975⟩⟩,⟨⟨(R Z587 u16 16),(R Z4774 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1339,(R Z5846 u112 112),Z1339,Z1339⟩,⟨(R u43 Z2251 43),(R Z7037 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,(R (R Z5138 u78 78) u96 96),Z932,Z932⟩,⟨Z1584,(R (R Z6272 u16 16) u104 104),Z1584,Z1584⟩,⟨(R u49 Z2530 49),(R (R Z7311 u16 16) u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3821,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1098,(R Z5381 u96 96),Z1098,Z1098⟩,⟨Z1883,(R (R Z6580 u30 30) u104 104),Z1883,Z1883⟩,⟨(R Z2757 u56 56),Z7423,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z400,(R Z4494 u112 112),Z400,Z400⟩,⟨Z1215,(R Z5669 u96 96),Z1215,Z1215⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6830 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3031 107),(R Z7771 u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4839 u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1381 u28 28),Z5988,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2313 109),(R Z7098 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z986,(R Z5198 u96 96),Z986,Z986⟩,⟨(R Z1621 u96 96),Z6332,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2587 49),(R Z7329 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z285,Z3876,Z285,Z285⟩,⟨Z1129,(R Z5433 u96 96),Z1129,Z1129⟩,⟨Z1943,Z6692,Z1943,Z1943⟩,⟨(R u120 Z2819 120),(R Z7468 u104 104),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z477,(R (R Z4571 u96 96) u112 112),Z477,Z477⟩,⟨Z1255,(R Z5754 u96 96),Z1255,Z1255⟩,⟨Z2206,(R Z6892 u30 30),Z2206,Z2206⟩,(R u92 Z3098 92)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4888,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u92 Z1447 92),Z6060,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 Z2331 45),(R Z7184 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z828 u96 96) u112 112),(R Z5002 u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1496,(R Z6172 u16 16),Z1496,Z1496⟩,⟨(R u49 Z2490 49),(R Z7232 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z176,Z3713,Z176,Z176⟩,⟨(R u92 Z1023 92),(R Z5268 u96 96),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1779,Z6422,Z1779,Z1779⟩,⟨(R u120 Z2661 120),(R (R Z7366 u16 16) u30 30),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4188 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1176 87),(R Z5502 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1992 u104 104),(R Z6765 u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u113 Z2924 113),Z7558,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4705 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1307,Z5793,Z1307,Z1307⟩,⟨(R u107 Z2238 107),(R Z6940 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z35,Z3522,Z35,Z35⟩,⟨Z906,(R Z5064 u78 78),Z906,Z906⟩,⟨(R (R Z1567 u96 96) u126 126),(R Z6240 u16 16),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u113 Z2513 113),(R Z7296 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3774,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1065 u23 23),(R Z5353 u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1850,Z6466,Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R Z7393 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4338,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1192 87),(R Z5638 u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2047 u104 104),Z6788,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2987,(R (R Z7654 u30 30) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4792,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1345 92),(R Z5867 u112 112),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2272 107),(R Z7056 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z944,(R (R Z5150 u78 78) u96 96),Z944,Z944⟩,⟨(R Z1594 u23 23),(R Z6284 u16 16),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u113 Z2550 113),(R Z7315 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z255,Z3842,Z255,Z255⟩,⟨Z1105,(R Z5385 u112 112),Z1105,Z1105⟩,⟨Z1887,(R Z6594 u30 30),Z1887,Z1887⟩,⟨(R u120 Z2773 120),Z7429,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z405 u104 104),(R Z4516 u96 96),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5701 u112 112),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6849 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7777 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4861 u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u92 Z1387 92),(R Z6008 u104 104),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2317 109),(R Z7140 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z993,(R Z5212 u96 96),Z993,Z993⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6350,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2604 113),(R Z7335 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3885,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1133,(R Z5444 u96 96),Z1133,Z1133⟩,⟨Z1956,Z6724,Z1956,Z1956⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7503 u30 30),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z485,(R Z4586 u96 96),Z485,Z485⟩,⟨Z1267,(R Z5760 u96 96),Z1267,Z1267⟩,⟨(R u43 Z2216 43),Z6910,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z724,(R (R Z4911 u78 78) u96 96),Z724,Z724⟩,⟨(R u92 Z1454 92),Z6072,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7190,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5016 u96 96) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1500,Z6184,Z1500,Z1500⟩,⟨(R u49 Z2495 49),(R Z7257 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z182,Z3735,Z182,Z182⟩,⟨Z1027,(R Z5274 u96 96),Z1027,Z1027⟩,⟨Z1784,Z6430,Z1784,Z1784⟩,⟨(R u120 Z2667 120),(R Z7373 u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z348,(R Z4234 u112 112),Z348,Z348⟩,⟨(R u87 Z1180 87),(R Z5598 u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1996,(R (R Z6770 u16 16) u30 30),Z1996,Z1996⟩,⟨(R u113 Z2937 113),(R Z7582 u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4745,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1327,(R Z5808 u112 112),Z1327,Z1327⟩,⟨(R u43 Z2243 43),(R Z6986 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,(R (R Z5083 u78 78) u112 112),Z921,Z921⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z6248 u16 16),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨Z2522,(R (R Z7301 u16 16) u104 104),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z213 1),Z3799,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1071 87),(R Z5368 u112 112),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1859,Z6480,Z1859,Z1859⟩,⟨(R u113 Z2720 113),Z7400,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z382,(R Z4430 u96 96),Z382,Z382⟩,⟨(R u87 Z1196 87),(R Z5653 u96 96),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2053,(R Z6800 u104 104),Z2053,Z2053⟩,⟨(R Z2995 u126 126),(R Z7658 u30 30),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u92 Z599 92),Z4800,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1349 92),Z5964,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2294 u112 112),(R Z7061 u16 16),(R Z2294 u112 112),(R Z2294 u112 112)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z960,(R Z5159 u78 78),Z960,Z960⟩,⟨Z1611,Z6298,Z1611,Z1611⟩,⟨(R u113 Z2554 113),(R Z7320 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z262,Z3854,Z262,Z262⟩,⟨Z1114,(R Z5398 u112 112),Z1114,Z1114⟩,⟨(R u45 Z1892 45),Z6624,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7453 u30 30),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4536 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1230 87),(R Z5711 u96 96),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2177,(R Z6853 u30 30),Z2177,Z2177⟩,⟨Z3052,(R (R Z7783 u30 30) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u109 Z657 109),(R Z4867 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1392 92),Z6032,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2322 109),(R Z7174 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3380⟩⟩,⟨⟨⟨Z158,Z3654,Z158,Z158⟩,⟨Z1001,Z5236,Z1001,Z1001⟩,⟨Z1731,(R Z6368 u30 30),Z1731,Z1731⟩,⟨(R u113 Z2616 113),(R Z7339 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4032 u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1137,Z5463,Z1137,Z1137⟩,⟨Z1964,(R Z6742 u104 104),Z1964,Z1964⟩,⟨(R u120 Z2870 120),Z7517,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z501,(R Z4602 u112 112),Z501,Z501⟩,⟨Z1279,(R Z5767 u96 96),Z1279,Z1279⟩,⟨(R u43 Z2225 43),(R Z6919 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z749 u16 16),(R Z4932 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u92 Z1461 92) u96 96),Z6092,(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7197,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3456,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z773,Z4954,Z773,Z773⟩,⟨Z1466,Z6120,Z1466,Z1466⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7210,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z164,Z3675,Z164,Z164⟩,⟨Z1016,(R Z5253 u112 112),Z1016,Z1016⟩,⟨Z1756,Z6396,Z1756,Z1756⟩,⟨(R Z2649 u56 56),(R Z7349 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4104 u112 112),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1142,(R (R Z5468 u96 96) u112 112),Z1142,Z1142⟩,⟨Z1979,Z6753,Z1979,Z1979⟩,⟨(R u120 (R Z2889 u104 104) 120),(R Z7534 u30 30),(R u120 (R Z2889 u104 104) 120),(R u120 (R Z2889 u104 104) 120)⟩⟩,⟨⟨Z509,Z4648,Z509,Z509⟩,⟨Z1293,(R Z5776 u96 96),Z1293,Z1293⟩,⟨(R u107 Z2230 107),(R (R Z6926 u16 16) u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3503,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5030,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1514,Z6204,Z1514,Z1514⟩,⟨(R u113 Z2506 113),(R Z7263 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z188,Z3761,Z188,Z188⟩,⟨(R u92 Z1032 92),(R Z5317 u96 96),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u107 Z1819 107),Z6440,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2674,(R Z7381 u16 16),Z2674,Z2674⟩⟩,⟨⟨Z359,(R Z4276 u96 96),Z359,Z359⟩,⟨(R u87 Z1185 87),(R Z5611 u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2018,(R Z6777 u16 16),Z2018,Z2018⟩,⟨Z2962,(R Z7601 u30 30),Z2962,Z2962⟩⟩,⟨⟨Z559,(R Z4761 u78 78),Z559,Z559⟩,⟨(R u92 Z1336 92),(R Z5829 u112 112),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2248 43),(R Z7005 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3557,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z929,(R Z5126 u78 78),Z929,Z929⟩,⟨Z1578,(R (R Z6260 u16 16) u30 30),Z1578,Z1578⟩,⟨(R u49 Z2527 49),(R Z7307 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1093,(R Z5376 u96 96),Z1093,Z1093⟩,⟨Z1873,(R Z6572 u30 30),Z1873,Z1873⟩,⟨Z2744,Z7409,Z2744,Z2744⟩⟩,⟨⟨Z391,Z4472,Z391,Z391⟩,⟨Z1201,(R Z5665 u96 96),Z1201,Z1201⟩,⟨Z2062,Z6821,Z2062,Z2062⟩,⟨(R u43 Z3009 43),(R Z7718 u104 104),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u92 Z608 92),Z4827,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1358,Z5978,Z1358,Z1358⟩,⟨(R u45 Z2310 45),(R Z7086 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z979 87),(R (R Z5184 u78 78) u112 112),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1616 87),(R Z6316 u30 30),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2575,(R (R Z7326 u16 16) u104 104),Z2575,Z2575⟩⟩,⟨⟨Z273,Z3873,Z273,Z273⟩,⟨Z1126,(R Z5411 u112 112),Z1126,Z1126⟩,⟨(R u109 Z1930 109),(R Z6668 u104 104),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2816 120),(R Z7458 u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z471,(R Z4568 u96 96),Z471,Z471⟩,⟨(R u120 Z1243 120),(R Z5744 u112 112),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2203,(R Z6870 u104 104),Z2203,Z2203⟩,⟨(R u92 Z3087 92),(R Z7821 u104 104),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4878 u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1441 92),Z6050,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2327 109),(R Z7180 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z808,Z4990,Z808,Z808⟩,⟨Z1493,(R Z6148 u104 104),Z1493,Z1493⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7227,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z172,Z3708,Z172,Z172⟩,⟨(R u92 Z1020 92),(R Z5263 u112 112),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1774,(R Z6414 u30 30),Z1774,Z1774⟩,⟨(R Z2654 u56 56),(R (R Z7363 u16 16) u30 30),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z333,(R (R Z4152 u78 78) u96 96),Z333,Z333⟩,⟨Z1146,Z5475,Z1146,Z1146⟩,⟨Z1989,Z6760,Z1989,Z1989⟩,⟨Z2893,Z7547,Z2893,Z2893⟩⟩,⟨⟨(R u43 Z519 43),Z4692,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1304,(R Z5787 u96 96),Z1304,Z1304⟩,⟨(R u107 Z2235 107),(R Z6930 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R Z5050 u112 112),Z899,Z899⟩,⟨Z1518,(R Z6234 u16 16),Z1518,Z1518⟩,⟨(R u113 Z2510 113),(R Z7293 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z192,Z3767,Z192,Z192⟩,⟨Z1042,Z5346,Z1042,Z1042⟩,⟨Z1837,(R Z6458 u30 30),Z1837,Z1837⟩,⟨(R u49 Z2688 49),(R (R Z7386 u16 16) u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z366,(R Z4330 u96 96),Z366,Z366⟩,⟨(R u87 Z1189 87),Z5617,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2043 u104 104),(R Z6784 u30 30),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2976,Z7641,Z2976,Z2976⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4784,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1341,Z5851,Z1341,Z1341⟩,⟨(R u43 Z2252 43),Z7039,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,(R (R Z5143 u78 78) u112 112),Z933,Z933⟩,⟨Z1585,(R Z6276 u16 16),Z1585,Z1585⟩,⟨(R u49 Z2531 49),(R Z7312 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z3823,Z244,Z244⟩,⟨Z1099,Z5382,Z1099,Z1099⟩,⟨(R Z1884 u104 104),(R Z6584 u30 30),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u120 Z2763 120),(R Z7425 u30 30),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4496 u112 112),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1218,(R Z5671 u96 96),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6833 u104 104),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3033 107),(R Z7772 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z613,(R Z4849 u96 96),Z613,Z613⟩,⟨(R Z1382 u28 28),(R Z5996 u30 30),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2314 109),(R Z7109 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z989,(R Z5203 u112 112),Z989,Z989⟩,⟨(R u64 Z1634 64),Z6336,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2588 49),(R Z7330 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z286,Z3879,Z286,Z286⟩,⟨Z1130,Z5435,Z1130,Z1130⟩,⟨Z1946,Z6696,Z1946,Z1946⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7474 u104 104),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z478,(R (R Z4572 u96 96) u112 112),Z478,Z478⟩,⟨Z1258,(R Z5755 u96 96),Z1258,Z1258⟩,⟨(R u43 Z2212 43),(R Z6901 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4889 u112 112),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u92 Z1448 92),(R Z6066 u30 30),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7185 u16 16),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z5007 u112 112),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1497,Z6176,Z1497,Z1497⟩,⟨(R u49 Z2491 49),Z7233,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z178,Z3715,Z178,Z178⟩,⟨(R u92 Z1024 92),(R Z5270 u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1780,Z6424,Z1780,Z1780⟩,⟨Z2662,(R (R Z7367 u16 16) u30 30),Z2662,Z2662⟩⟩,⟨⟨(R u87 Z340 87),Z4212,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1177 87),Z5587,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1993 u104 104),(R Z6766 u16 16),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u113 Z2928 113),Z7559,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4706 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1315,(R Z5797 u112 112),Z1315,Z1315⟩,⟨(R u107 Z2239 107),(R Z6950 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,(R (R Z5068 u78 78) u112 112),Z907,Z907⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z6242 u16 16),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2515 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3793,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1067,(R Z5358 u112 112),Z1067,Z1067⟩,⟨Z1853,Z6468,Z1853,Z1853⟩,⟨(R u113 Z2712 113),(R Z7395 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4339,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1193 87),(R Z5644 u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2048,Z6791,Z2048,Z2048⟩,⟨Z2988,(R Z7655 u30 30),Z2988,Z2988⟩⟩,⟨⟨(R u92 Z594 92),Z4793,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1346 92),Z5882,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2276 107),(R Z7057 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z957 u23 23),(R (R (R Z5152 u78 78) u96 96) u112 112),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1596 u23 23),(R Z6286 u16 16),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u113 Z2551 113),(R Z7316 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z256,Z3847,Z256,Z256⟩,⟨Z1107,Z5391,Z1107,Z1107⟩,⟨(R Z1888 u104 104),(R Z6596 u30 30),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2776 120),Z7432,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z406,Z4520,Z406,Z406⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5708 u96 96),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2155,(R (R Z6850 u30 30) u104 104),Z2155,Z2155⟩,⟨(R u107 Z3042 107),(R Z7778 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4862 u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u92 Z1388 92),Z6012,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2319 109),(R Z7141 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z995,(R Z5217 u112 112),Z995,Z995⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6352,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7336 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4008,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1134,(R Z5449 u112 112),Z1134,Z1134⟩,⟨Z1957,(R Z6725 u104 104),Z1957,Z1957⟩,⟨(R u87 Z2828 87),Z7504,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z489,(R Z4588 u96 96),Z489,Z489⟩,⟨Z1275,(R Z5762 u96 96),Z1275,Z1275⟩,⟨(R u43 Z2218 43),(R Z6911 u104 104),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z746 u16 16),(R (R Z4916 u78 78) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1455 92),Z6076,(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u45 Z2336 45),(R Z7193 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5018 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1501,Z6186,Z1501,Z1501⟩,⟨(R u49 Z2496 49),(R Z7258 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z183,Z3756,Z183,Z183⟩,⟨Z1028,(R Z5276 u96 96),Z1028,Z1028⟩,⟨(R u43 Z1789 43),Z6432,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2668,(R Z7375 u16 16),Z2668,Z2668⟩⟩,⟨⟨Z353,(R Z4236 u112 112),Z353,Z353⟩,⟨(R u87 Z1181 87),(R Z5603 u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1999,(R (R Z6773 u16 16) u104 104),Z1999,Z1999⟩,⟨Z2942,(R Z7597 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z554 107),(R Z4746 u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5810 u112 112),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2244 43),(R Z7001 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,(R (R Z5092 u78 78) u96 96),Z922,Z922⟩,⟨Z1572,(R Z6250 u16 16),Z1572,Z1572⟩,⟨(R u49 Z2523 49),(R Z7302 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1072 87),Z5372,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1862,Z6484,Z1862,Z1862⟩,⟨(R u113 Z2725 113),(R Z7402 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z384,(R Z4432 u96 96),Z384,Z384⟩,⟨(R u87 Z1197 87),(R Z5658 u112 112),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2054,Z6801,Z2054,Z2054⟩,⟨Z2996,(R Z7697 u30 30),Z2996,Z2996⟩⟩,⟨⟨Z602,(R Z4803 u96 96),Z602,Z602⟩,⟨Z1350,(R Z5966 u16 16),Z1350,Z1350⟩,⟨(R u45 Z2299 45),(R Z7064 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3324⟩⟩,⟨⟨⟨Z87,Z3606,Z87,Z87⟩,⟨(R Z962 u23 23),(R (R Z5160 u78 78) u112 112),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u87 Z1612 87),Z6300,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2555 113),(R Z7321 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z267,Z3861,Z267,Z267⟩,⟨Z1122,Z5402,Z1122,Z1122⟩,⟨Z1913,(R Z6632 u104 104),Z1913,Z1913⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7454 u30 30),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4552,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u120 (R u87 Z1231 87) 120),(R (R Z5712 u96 96) u112 112),(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨Z2178,(R Z6854 u30 30),Z2178,Z2178⟩,⟨(R u64 Z3063 64),(R (R Z7784 u30 30) u104 104),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4868,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1393 92),Z6036,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2323 109),(R Z7175 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3382⟩⟩,⟨⟨⟨Z159,Z3656,Z159,Z159⟩,⟨Z1002,(R Z5237 u96 96),Z1002,Z1002⟩,⟨Z1742,Z6372,Z1742,Z1742⟩,⟨(R u113 Z2617 113),(R Z7340 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4080,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1138,(R Z5464 u96 96),Z1138,Z1138⟩,⟨Z1965,(R Z6748 u16 16),Z1965,Z1965⟩,⟨(R u120 Z2873 120),Z7520,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z505,(R Z4604 u112 112),Z505,Z505⟩,⟨Z1280,(R (R Z5769 u96 96) u112 112),Z1280,Z1280⟩,⟨(R u107 Z2226 107),(R Z6920 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3150 109)⟩,⟨⟨Z750,(R Z4942 u96 96),Z750,Z750⟩,⟨(R (R u92 Z1462 92) u96 96),Z6096,(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨(R u109 Z2360 109),Z7203,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29380 ok29380)
