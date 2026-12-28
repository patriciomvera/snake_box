import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s32105 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 205077) (lf 3589) (lf 3589)) (node (lf 6589009423) (lf 54041640) (lf 6589009423) (lf 6589009423)) (node (lf 10890807817) (lf 8880643780942912) (lf 10890807817) (lf 10890807817)) (node (lf 15194165801) (lf 8390116636153864) (lf 15194165801) (lf 15194165801))) (node (node (lf 71179) (lf 215375) (lf 71179) (lf 71179)) (node (lf 10774259677545490) (lf 33885845616) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 8389164252632206) (lf 14522669618212) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32409245359) (lf 8315216164049956) (lf 32409245359) (lf 32409245359))) (node (node (lf 41758343) (lf 219519) (lf 41758343) (lf 41758343)) (node (lf 50688665) (lf 7894102402167838) (lf 50688665) (lf 50688665)) (node (lf 102039) (lf 16385212734514) (lf 102039) (lf 102039)) (node (lf 125557) (lf 16789862905894) (lf 125557) (lf 125557))) (node (node (lf 60115589) (lf 17343522076702) (lf 60115589) (lf 60115589)) (node (lf 98881) (lf 16522768597032) (lf 98881) (lf 98881)) (node (lf 115297) (lf 8385168833792008) (lf 115297) (lf 115297)) (node (lf 6849983639570143324) (lf 9021516561817648) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 99979) (lf 208167) (lf 99979) (lf 99979)) (node (lf 23802500775) (lf 45677614) (lf 23802500775) (lf 23802500775)) (node (lf 8177645701663940) (lf 8882981316911176) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 28628523) (lf 12113702576142) (lf 28628523) (lf 28628523))) (node (node (lf 9502945590383622) (lf 213345) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 64320149) (lf 17337741758488) (lf 64320149) (lf 64320149)) (node (lf 30253883085) (lf 16795915315236) (lf 30253883085) (lf 30253883085)) (node (lf 15195755057) (lf 8175440747327524) (lf 15195755057) (lf 15195755057))) (node (node (lf 12664958429320) (lf 47744566) (lf 12664958429320) (lf 12664958429320)) (node (lf 33737762475) (lf 14177451678750) (lf 33737762475) (lf 33737762475)) (node (lf 59093657) (lf 31730751548) (lf 59093657) (lf 59093657)) (node (lf 125653) (lf 8315629286219818) (lf 125653) (lf 125653))) (node (node (lf 8104935922943110) (lf 26222853184) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17331155505) (lf 12805209617454) (lf 17331155505) (lf 17331155505)) (node (lf 117443) (lf 11700580406280) (lf 117443) (lf 117443)) (node (lf 17347436095) (lf 17616915691576) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 100997) (lf 214327) (lf 100997) (lf 100997)) (node (lf 25681546895) (lf 26893914176) (lf 25681546895) (lf 25681546895)) (node (lf 14651005509) (lf 15343537888264) (lf 14651005509) (lf 14651005509)) (node (lf 16806894157) (lf 9018489146722324) (lf 16806894157) (lf 16806894157))) (node (node (lf 13380115) (lf 207213) (lf 13380115) (lf 13380115)) (node (lf 5588619561984091158) (lf 8459662894612504) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 109267) (lf 15348110221354) (lf 109267) (lf 109267)) (node (lf 32409246441) (lf 9020690317477924) (lf 32409246441) (lf 32409246441))) (node (node (lf 49100427) (lf 55674452) (lf 49100427) (lf 49100427)) (node (lf 17062723127) (lf 15416541862952) (lf 17062723127) (lf 17062723127)) (node (lf 128735) (lf 16247781644368) (lf 128735) (lf 128735)) (node (lf 67496681) (lf 16240641865770) (lf 67496681) (lf 67496681))) (node (node (lf 14103628297) (lf 39866392) (lf 14103628297) (lf 14103628297)) (node (lf 38467) (lf 17340695115822) (lf 38467) (lf 38467)) (node (lf 27576901) (lf 7330599735944200) (lf 27576901) (lf 27576901)) (node (lf 17343758913) (lf 16381571008572) (lf 17343758913) (lf 17343758913)))) (node (node (node (lf 52252295) (lf 222127) (lf 52252295) (lf 52252295)) (node (lf 17064489) (lf 28507678796) (lf 17064489) (lf 17064489)) (node (lf 62233285) (lf 14521858541582) (lf 62233285) (lf 62233285)) (node (lf 17349582640332) (lf 5992772710976548) (lf 17349582640332) (lf 17349582640332))) (node (node (lf 55915157) (lf 207221) (lf 55915157) (lf 55915157)) (node (lf 8668436978551958) (lf 6415534129699870) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 45639) (lf 16385210637354) (lf 45639) (lf 45639)) (node (lf 34557252273) (lf 12116923801638) (lf 34557252273) (lf 34557252273))) (node (node (lf 25443865) (lf 13424765463576) (lf 25443865) (lf 25443865)) (node (lf 5733016363415919646) (lf 14594320924712) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 59095757) (lf 5780425768183816) (lf 59095757) (lf 59095757)) (node (lf 128635) (lf 8175442357940272) (lf 128635) (lf 128635))) (node (node (lf 16015915) (lf 25005945886) (lf 16015915) (lf 16015915)) (node (lf 8036632260609156) (lf 8459667458015290) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64342693) (lf 6909211901459464) (lf 64342693) (lf 64342693)) (node (lf 203659) (lf 8317006360119358) (lf 203659) (lf 203659))))) (node (node (node (node (lf 4650039322884967428) (lf 206113) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6319525391) (lf 66123816) (lf 6319525391) (lf 6319525391)) (node (lf 14114132489) (lf 14594331945024) (lf 14114132489) (lf 14114132489)) (node (lf 12673603213496360) (lf 5851894829828110) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 87691) (lf 211285) (lf 87691) (lf 87691)) (node (lf 49112723) (lf 6414433812757528) (lf 49112723) (lf 49112723)) (node (lf 10892384841) (lf 14524548673572) (lf 10892384841) (lf 10892384841)) (node (lf 16524813913294) (lf 12116655366180) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 78361) (lf 42807320) (lf 78361) (lf 78361)) (node (lf 95803) (lf 7894514719031326) (lf 95803) (lf 95803)) (node (lf 25473621) (lf 16246164740152) (lf 25473621) (lf 25473621)) (node (lf 25579378755668) (lf 8177090283216934) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 5298136284355380230) (lf 26886311976) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17331158589) (lf 32245342248) (lf 17331158589) (lf 17331158589)) (node (lf 15491736383696) (lf 6203875186985992) (lf 15491736383696) (lf 15491736383696)) (node (lf 6849983638762731580) (lf 9023440707180592) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 5509637) (lf 204075) (lf 5509637) (lf 5509637)) (node (lf 25682075303) (lf 27696602166) (lf 25682075303) (lf 25682075303)) (node (lf 8177645701663880) (lf 15420576284748) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62248651) (lf 8316175283941390) (lf 62248651) (lf 62248651))) (node (node (lf 27824823947) (lf 197987) (lf 27824823947) (lf 27824823947)) (node (lf 32797451412) (lf 6768201681630232) (lf 32797451412) (lf 32797451412)) (node (lf 32405562063) (lf 14522670142502) (lf 32405562063) (lf 32405562063)) (node (lf 17343765097) (lf 13078728570916) (lf 17343765097) (lf 17343765097))) (node (node (lf 14868143221896) (lf 51213370) (lf 14868143221896) (lf 14868143221896)) (node (lf 17205419660442) (lf 8881876168130590) (lf 17205419660442) (lf 17205419660442)) (node (lf 47691) (lf 32002333756) (lf 47691) (lf 47691)) (node (lf 33353319) (lf 8315766725174314) (lf 33353319) (lf 33353319))) (node (node (lf 14103629349) (lf 14183643782220) (lf 14103629349) (lf 14103629349)) (node (lf 25954185905) (lf 7895066622332974) (lf 25954185905) (lf 25954185905)) (node (lf 118467) (lf 8174474916549640) (lf 118467) (lf 118467)) (node (lf 6886012573489609790) (lf 9023166903013432) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 69127) (lf 198969) (lf 69127) (lf 69127)) (node (lf 8386960926004390) (lf 30115151936) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 11688645606021706) (lf 15349175054344) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 32823885) (lf 11702191019028) (lf 32823885) (lf 32823885))) (node (node (lf 76309) (lf 205711) (lf 76309) (lf 76309)) (node (lf 24878343847) (lf 16513108598808) (lf 24878343847) (lf 24878343847)) (node (lf 109141) (lf 28364535850) (lf 109141) (lf 109141)) (node (lf 32409244369) (lf 8319476771639332) (lf 32409244369) (lf 32409244369))) (node (node (lf 81439) (lf 62998128) (lf 81439) (lf 81439)) (node (lf 8471211567) (lf 12806265531432) (lf 8471211567) (lf 8471211567)) (node (lf 108187) (lf 16386969361516) (lf 108187) (lf 108187)) (node (lf 64344761) (lf 8316591358901290) (lf 64344761) (lf 64344761))) (node (node (lf 14107824649) (lf 25809682456) (lf 14107824649) (lf 14107824649)) (node (lf 100933) (lf 7894517940256822) (lf 100933) (lf 100933)) (node (lf 28625445) (lf 8175436989231112) (lf 28625445) (lf 28625445)) (node (lf 34560402145) (lf 16383181627452) (lf 34560402145) (lf 34560402145)))) (node (node (node (lf 9291426234108932) (lf 204101) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 10703754299202600) (lf 53541964) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 10892381711) (lf 15347297571854) (lf 10892381711) (lf 10892381711)) (node (lf 17075330639) (lf 6696460157996068) (lf 17075330639) (lf 17075330639))) (node (node (lf 55913093) (lf 201607) (lf 55913093) (lf 55913093)) (node (lf 7664849433) (lf 7893277768440862) (lf 7664849433) (lf 7664849433)) (node (lf 111315) (lf 15349185540144) (lf 111315) (lf 111315)) (node (lf 9023792654438576) (lf 12254362756134) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 38679904286) (lf 15419375140888) (lf 38679904286) (lf 38679904286)) (node (lf 25954184879) (lf 25802866728) (lf 25954184879) (lf 25954184879)) (node (lf 66435797) (lf 8313700577454088) (lf 66435797) (lf 66435797)) (node (lf 33355323) (lf 13492657616944) (lf 33355323) (lf 33355323))) (node (node (lf 28604971) (lf 27690310686) (lf 28604971) (lf 28604971)) (node (lf 27041351) (lf 16517672001594) (lf 27041351) (lf 27041351)) (node (lf 29151847) (lf 7331836686534664) (lf 29151847) (lf 29151847)) (node (lf 209815) (lf 8319482677219408) (lf 209815) (lf 209815))))) (node (node (node (node (lf 83589) (lf 204069) (lf 83589) (lf 83589)) (node (lf 14910510607) (lf 25815449646) (lf 14910510607) (lf 14910510607)) (node (lf 28104298121) (lf 8882980243169344) (lf 28104298121) (lf 28104298121)) (node (lf 32407670473) (lf 8174063404992526) (lf 32407670473) (lf 32407670473))) (node (node (lf 53288587) (lf 210263) (lf 53288587) (lf 53288587)) (node (lf 48588453) (lf 10878111464472) (lf 48588453) (lf 48588453)) (node (lf 15187877449) (lf 15349987703844) (lf 15187877449) (lf 15187877449)) (node (lf 16524812852398) (lf 8315628480913444) (lf 16524812852398) (lf 16524812852398))) (node (node (lf 14955017) (lf 41453086) (lf 14955017) (lf 14955017)) (node (lf 8471209515) (lf 7472852006637598) (lf 8471209515) (lf 8471209515)) (node (lf 25473561) (lf 29980392508) (lf 25473561) (lf 25473561)) (node (lf 64349909) (lf 8390120662685734) (lf 64349909) (lf 64349909))) (node (node (lf 5299825684776764422) (lf 15419380908078) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17071665) (lf 7471617203530798) (lf 17071665) (lf 17071665)) (node (lf 52837) (lf 6907562634005512) (lf 52837) (lf 52837)) (node (lf 34560400093) (lf 16241715607602) (lf 34560400093) (lf 34560400093)))) (node (node (node (lf 18098693) (lf 219437) (lf 18098693) (lf 18098693)) (node (lf 32128197295) (lf 33870641206) (lf 32128197295) (lf 32128197295)) (node (lf 28089931) (lf 8881883415887956) (lf 28089931) (lf 28089931)) (node (lf 62772907) (lf 16236883769358) (lf 62772907) (lf 62772907))) (node (node (lf 27829018247) (lf 209251) (lf 27829018247) (lf 27829018247)) (node (lf 8470687283) (lf 7261744967225368) (lf 8470687283) (lf 8470687283)) (node (lf 32405562057) (lf 28363487270) (lf 32405562057) (lf 32405562057)) (node (lf 17343765041) (lf 16239836559396) (lf 17343765041) (lf 17343765041))) (node (node (lf 81563) (lf 51216448) (lf 81563) (lf 81563)) (node (lf 32799291) (lf 17338547632158) (lf 32799291) (lf 32799291)) (node (lf 63051) (lf 34415116348) (lf 63051) (lf 63051)) (node (lf 126647) (lf 8175441552633898) (lf 126647) (lf 126647))) (node (node (lf 7661178377) (lf 28505341012) (lf 7661178377) (lf 7661178377)) (node (lf 25953923248) (lf 14042160207918) (lf 25953923248) (lf 25953923248)) (node (lf 120483) (lf 6486037360566280) (lf 120483) (lf 120483)) (node (lf 17347443297) (lf 15968447265852) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 37556871) (lf 207161) (lf 37556871) (lf 37556871)) (node (lf 8386960790473870) (lf 27432884296) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 31863445189) (lf 14311926571016) (lf 31863445189) (lf 31863445189)) (node (lf 34019333837) (lf 12664263700500) (lf 34019333837) (lf 34019333837))) (node (node (lf 9716662359303172) (lf 213361) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 24878337687) (lf 12803044298782) (lf 24878337687) (lf 24878337687)) (node (lf 6128983214411523092) (lf 14526160865322) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32409232049) (lf 9023439096567844) (lf 32409232049) (lf 32409232049))) (node (node (lf 25677346447) (lf 66123843) (lf 25677346447) (lf 25677346447)) (node (lf 17062196783) (lf 16517131430952) (lf 17062196783) (lf 17062196783)) (node (lf 8811378329097370) (lf 17624993693812) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 67482297) (lf 8319477576945706) (lf 67482297) (lf 67482297))) (node (node (lf 25144678027) (lf 28494047256) (lf 25144678027) (lf 25144678027)) (node (lf 5840189336398889988) (lf 8881879389356086) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62247653) (lf 13074970474504) (lf 62247653) (lf 62247653)) (node (lf 67494593) (lf 16386402865212) (lf 67494593) (lf 67494593)))) (node (node (node (lf 27017941639) (lf 213321) (lf 27017941639) (lf 27017941639)) (node (lf 63005358) (lf 33876932686) (lf 63005358) (lf 63005358)) (node (lf 6020685853485732878) (lf 15349981936654) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 14925209135) (lf 8385310030842916) (lf 14925209135) (lf 14925209135))) (node (node (lf 14430743) (lf 217469) (lf 14430743) (lf 14430743)) (node (lf 21449081646104) (lf 6556821374921758) (lf 21449081646104) (lf 21449081646104)) (node (lf 111255) (lf 14527773057072) (lf 111255) (lf 111255)) (node (lf 9023792384942256) (lf 8316178505166886) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 26147) (lf 12528863702046) (lf 26147) (lf 26147)) (node (lf 25684700831) (lf 17344184225832) (lf 25684700831) (lf 25684700831)) (node (lf 129757) (lf 6274106492733448) (lf 129757) (lf 129757)) (node (lf 65922747) (lf 16378886649904) (lf 65922747) (lf 65922747))) (node (node (lf 28604965) (lf 33864349726) (lf 28604965) (lf 28604965)) (node (lf 60661447) (lf 7895069038252096) (lf 60661447) (lf 60661447)) (node (lf 64869095) (lf 8177086256685064) (lf 64869095) (lf 64869095)) (lf 201993)))) (node (node (node (node (lf 83591) (lf 200999) (lf 83591) (lf 83591)) (node (lf 5442533085787212814) (lf 28499814446) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 31325522569) (lf 8880507415730248) (lf 31325522569) (lf 31325522569)) (node (lf 63296201) (lf 8314938333350926) (lf 63296201) (lf 63296201))) (node (node (lf 105093) (lf 210267) (lf 105093) (lf 105093)) (node (lf 64317093) (lf 14039194292248) (lf 64317093) (lf 64317093)) (node (lf 15192072781) (lf 16246159497252) (lf 15192072781) (lf 15192072781)) (node (lf 17343766125) (lf 12666411184164) (lf 17343766125) (lf 17343766125))) (node (node (lf 24870465161) (lf 45696558) (lf 24870465161) (lf 24870465161)) (node (lf 33738815155) (lf 8880501778585630) (lf 33738815155) (lf 33738815155)) (node (lf 111317) (lf 29985120316) (lf 111317) (lf 111317)) (node (lf 66448085) (lf 12117460672554) (lf 66448085) (lf 66448085))) (node (node (lf 12530342511750) (lf 15418170064954) (lf 12530342511750) (lf 12530342511750)) (node (lf 17331157561) (lf 7260785847333934) (lf 17331157561) (lf 17331157561)) (node (lf 6381115388755739682) (lf 8385306272746504) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17626208790748) (lf 13493731358776) (lf 17626208790748) (lf 17626208790748)))) (node (node (node (lf 43324037) (lf 197939) (lf 43324037) (lf 43324037)) (node (lf 32123999911) (lf 30113579066) (lf 32123999911) (lf 32123999911)) (node (lf 61710027) (lf 8882984538136672) (lf 61710027) (lf 61710027)) (node (lf 121453) (lf 5851895635134484) (lf 121453) (lf 121453))) (node (node (lf 14179603649670) (lf 207209) (lf 14179603649670) (lf 14179603649670)) (node (lf 15986880039) (lf 7895338547451928) (lf 15986880039) (lf 15986880039)) (node (lf 16522794081480) (lf 16246160021542) (lf 16522794081480) (lf 16522794081480)) (node (lf 17343750705) (lf 8175853064191012) (lf 17343750705) (lf 17343750705))) (node (node (lf 41760403) (lf 54085198) (lf 41760403) (lf 41760403)) (node (lf 8740697647) (lf 13767268129832) (lf 8740697647) (lf 8740697647)) (node (lf 113355) (lf 15972899016766) (lf 113355) (lf 113355)) (node (lf 64875241) (lf 13079533877290) (lf 64875241) (lf 64875241))) (node (node (lf 6587435529) (lf 30115953760) (lf 6587435529) (lf 6587435529)) (node (lf 34410426544) (lf 8881878315614254) (lf 34410426544) (lf 34410426544)) (node (lf 8530729332999330) (lf 8174887233413128) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 17347428929) (lf 17617720998972) (lf 17347428929) (lf 17347428929)))) (node (node (node (lf 39657095) (lf 205119) (lf 39657095) (lf 39657095)) (node (lf 29647407) (lf 32264740936) (lf 29647407) (lf 29647407)) (node (lf 58041037) (lf 15972884860936) (lf 58041037) (lf 58041037)) (node (lf 34019330765) (lf 15962810120212) (lf 34019330765) (lf 34019330765))) (node (node (lf 40184467) (lf 212339) (lf 40184467) (lf 40184467)) (node (lf 6697699689188502) (lf 14589757509662) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 7755433910044820) (lf 15972893773866) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34557254353) (lf 11704606938150) (lf 34557254353) (lf 34557254353))) (node (node (lf 15281266963598) (lf 99966) (lf 15281266963598) (lf 15281266963598)) (node (lf 17062194719) (lf 24997557288) (lf 17062194719) (lf 17062194719)) (node (lf 24422989) (lf 6483700898339848) (lf 24422989) (lf 24422989)) (node (lf 17625267679416) (lf 12255704933424) (lf 17625267679416) (lf 17625267679416))) (node (node (lf 16103756350602) (lf 39910424) (lf 16103756350602) (lf 16103756350602)) (node (lf 30791801541) (lf 7894518477127738) (lf 30791801541) (lf 30791801541)) (node (lf 64346853) (lf 16236078462984) (lf 64346853) (lf 64346853)) (node (lf 197891) (lf 16799258171452) (lf 197891) (lf 197891)))) (node (node (node (lf 26879528068) (lf 216397) (lf 26879528068) (lf 26879528068)) (node (lf 91699) (lf 55639124) (lf 91699) (lf 91699)) (node (lf 28105870991) (lf 14522665423892) (lf 28105870991) (lf 28105870991)) (node (lf 6597710796860988462) (lf 11704338502692) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 40185479) (lf 211867) (lf 40185479) (lf 40185479)) (node (lf 94903) (lf 8456777481874462) (lf 94903) (lf 94903)) (node (lf 114375) (lf 16247773255728) (lf 114375) (lf 114375)) (node (lf 65923827) (lf 14315952306214) (lf 65923827) (lf 65923827))) (node (node (lf 91811) (lf 15415081746462) (lf 91811) (lf 91811)) (node (lf 13219823971486) (lf 27413485608) (lf 13219823971486) (lf 13219823971486)) (node (lf 48671) (lf 6907425195051016) (lf 48671) (lf 48671)) (node (lf 17346914925) (lf 8316592164207664) (lf 17346914925) (lf 17346914925))) (node (node (lf 89647) (lf 48788520) (lf 89647) (lf 89647)) (node (lf 10890808901) (lf 8458293873776704) (lf 10890808901) (lf 10890808901)) (node (lf 64868007) (lf 9021511193108488) (lf 64868007) (lf 64868007)) (lf 204047))))) (node (node (node (node (node (lf 5639) (lf 206101) (lf 5639) (lf 5639)) (node (lf 14911036967) (lf 55617576) (lf 14911036967) (lf 14911036967)) (node (lf 14116229701) (lf 14182015081536) (lf 14116229701) (lf 14116229701)) (node (lf 12674084653025352) (lf 8601222870259720) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 11279883) (lf 216399) (lf 11279883) (lf 11279883)) (node (lf 49114803) (lf 62979184) (lf 49114803) (lf 49114803)) (node (lf 8389164252630158) (lf 15347303339044) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32409243343) (lf 8385584908751908) (lf 32409243343) (lf 32409243343))) (node (node (lf 48053911) (lf 221567) (lf 48053911) (lf 48053911)) (node (lf 99001) (lf 8457052359783454) (lf 99001) (lf 99001)) (node (lf 126615) (lf 29978818616) (lf 126615) (lf 126615)) (node (lf 16807945813) (lf 17614499772454) (lf 16807945813) (lf 16807945813))) (node (node (lf 30644978820) (lf 26213940254) (lf 30644978820) (lf 30644978820)) (node (lf 8740698681) (lf 17347405463592) (lf 8740698681) (lf 8740698681)) (node (lf 33866321) (lf 8596275067897864) (lf 33866321) (lf 33866321)) (node (lf 6849983639570143292) (lf 8319478382252080) (lf 6849983639570143292) (lf 6849983639570143292)))) (node (node (node (lf 99987) (lf 197931) (lf 99987) (lf 99987)) (node (lf 25682075307) (lf 25012237366) (lf 25682075307) (lf 25682075307)) (node (lf 7614145052117128) (lf 17344184776776) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29152811) (lf 8315625528123406) (lf 29152811) (lf 29152811))) (node (node (lf 9505146761122822) (lf 217441) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 64309909) (lf 20434145304) (lf 64309909) (lf 64309909)) (node (lf 32401366733) (lf 16797525927972) (lf 32401366733) (lf 32401366733)) (node (lf 17343766097) (lf 8316178236731428) (lf 17343766097) (lf 17343766097))) (node (node (lf 14863981684872) (lf 51211318) (lf 14863981684872) (lf 14863981684872)) (node (lf 13081846043802) (lf 7895889108576286) (lf 13081846043802) (lf 13081846043802)) (node (lf 111305) (lf 31703744060) (lf 111305) (lf 111305)) (node (lf 66448101) (lf 8385998030921770) (lf 66448101) (lf 66448101))) (node (node (lf 6587436581) (lf 14045667956808) (lf 6587436581) (lf 6587436581)) (node (lf 33849913) (lf 7894516866514990) (lf 33849913) (lf 33849913)) (node (lf 117411) (lf 6696731277808648) (lf 117411) (lf 117411)) (node (lf 6886012574028586078) (lf 8316593237949496) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 43330181) (lf 217399) (lf 43330181) (lf 43330181)) (node (lf 32128196263) (lf 27430787136) (lf 32128196263) (lf 32128196263)) (node (lf 5984586550283113540) (lf 15346490689544) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32825965) (lf 11427313110036) (lf 32825965) (lf 32825965))) (node (node (lf 39660179) (lf 197999) (lf 39660179) (lf 39660179)) (node (lf 5588619561984085014) (lf 8881875362824216) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 108227) (lf 14523744937002) (lf 108227) (lf 108227)) (node (lf 34557255405) (lf 8177090014781476) (lf 34557255405) (lf 34557255405))) (node (node (lf 79509) (lf 58803808) (lf 79509) (lf 79509)) (node (lf 8740691487) (lf 16516057685032) (lf 8740691487) (lf 8740691487)) (node (lf 114331) (lf 16248990390376) (lf 114331) (lf 114331)) (node (lf 67496665) (lf 16378081343530) (lf 67496665) (lf 67496665))) (node (node (lf 7663276553) (lf 23393754136) (lf 7663276553) (lf 7663276553)) (node (lf 101059) (lf 6768205708162102) (lf 101059) (lf 101059)) (node (lf 27576869) (lf 12662653087752) (lf 27576869) (lf 27576869)) (node (lf 67500785) (lf 17618526308412) (lf 67500785) (lf 67500785)))) (node (node (node (lf 6977933276680327) (lf 198981) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 29647401) (lf 30118297676) (lf 29647401) (lf 29647401)) (node (lf 62241485) (lf 15346492262414) (lf 62241485) (lf 62241485)) (node (lf 17349179197644) (lf 6203878945082404) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 40184453) (lf 203659) (lf 40184453) (lf 40184453)) (node (lf 94777) (lf 6556271619103774) (lf 94777) (lf 94777)) (node (lf 61017) (lf 16795916888106) (lf 61017) (lf 61017)) (node (lf 32407659185) (lf 8174891259944998) (lf 32407659185) (lf 32407659185))) (node (node (lf 25461279) (lf 13770107686936) (lf 25461279) (lf 25461279)) (node (lf 25954186935) (lf 15418957791272) (lf 25954186935) (lf 25954186935)) (node (lf 66437853) (lf 5991532002289672) (lf 66437853) (lf 66437853)) (node (lf 33356411) (lf 8316179847344176) (lf 33356411) (lf 33356411))) (node (node (lf 28598827) (lf 25811255326) (lf 28598827) (lf 28598827)) (node (lf 8036632797480068) (lf 8881879926227002) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 60132005) (lf 7331424369671176) (lf 60132005) (lf 60132005)) (node (lf 205711) (lf 9020693807138878) (lf 205711) (lf 205711))))) (node (node (node (node (lf 69253) (lf 198949) (lf 69253) (lf 69253)) (node (lf 14910510631) (lf 64552) (lf 14910510631) (lf 14910510631)) (node (lf 5912387943877872708) (lf 8459668263321664) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 12674084653010984) (lf 5992632319232014) (lf 12674084653010984) (lf 12674084653010984))) (node (node (lf 104075) (lf 212309) (lf 104075) (lf 104075)) (node (lf 63796915) (lf 6555171302161432) (lf 63796915) (lf 63796915)) (node (lf 13040393805) (lf 15349182394404) (lf 13040393805) (lf 13040393805)) (node (lf 16524813913262) (lf 6697147352768548) (lf 16524813913262) (lf 16524813913262))) (node (node (lf 6564361) (lf 39880216) (lf 6564361) (lf 6564361)) (node (lf 8471737907) (lf 8457464676646942) (lf 8471737907) (lf 8471737907)) (node (lf 23374409) (lf 16247775352888) (lf 23374409) (lf 23374409)) (node (lf 13097123365570644) (lf 8317827772620838) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 5299825684777029154) (lf 30107549736) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8740696625) (lf 33855961128) (lf 8740696625) (lf 8740696625)) (node (lf 17622443342040) (lf 6485350165793800) (lf 17622443342040) (lf 17622443342040)) (node (lf 34560407277) (lf 9023578146135088) (lf 34560407277) (lf 34560407277)))) (node (node (node (lf 9703941) (lf 207147) (lf 9703941) (lf 9703941)) (node (lf 23802498703) (lf 28501911606) (lf 23802498703) (lf 23802498703)) (node (lf 8177645701662856) (lf 17344721647692) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62248619) (lf 13075775780878) (lf 62248619) (lf 62248619))) (node (node (lf 27829018251) (lf 200035) (lf 27829018251) (lf 27829018251)) (node (lf 32795871380) (lf 7894101596861464) (lf 32795871380) (lf 32795871380)) (node (lf 30253882057) (lf 15347303863334) (lf 30253882057) (lf 30253882057)) (node (lf 15195230801) (lf 13491047004196) (lf 15195230801) (lf 15195230801))) (node (node (lf 14868143220872) (lf 50364451) (lf 14868143220872) (lf 14868143220872)) (node (lf 17205014647962) (lf 15414402269214) (lf 17205014647962) (lf 17205014647962)) (node (lf 63069) (lf 32804497468) (lf 63069) (lf 63069)) (node (lf 33353271) (lf 12667216490538) (lf 33353271) (lf 33353271))) (node (node (lf 7663276583) (lf 17344989535299) (lf 7663276583) (lf 7663276583)) (node (lf 34544647865) (lf 8880229048160302) (lf 34544647865) (lf 34544647865)) (node (lf 118435) (lf 8315212405953544) (lf 118435) (lf 118435)) (node (lf 6885977045520137278) (lf 9023441780922424) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 3936775) (lf 201017) (lf 3936775) (lf 3936775)) (node (lf 8385998717799566) (lf 32262643776) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 11688645606021700) (lf 28355622920) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 6561611630829422668) (lf 12114507882516) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 11415071251) (lf 207215) (lf 11415071251) (lf 11415071251)) (node (lf 25684176551) (lf 17337742325784) (lf 25684176551) (lf 25684176551)) (node (lf 15725791765) (lf 29975148586) (lf 15725791765) (lf 15725791765)) (node (lf 32409244337) (lf 8389845516341284) (lf 32409244337) (lf 32409244337))) (node (node (lf 8140303) (lf 62971971) (lf 8140303) (lf 8140303)) (node (lf 8471211551) (lf 13218583964712) (lf 8471211551) (lf 8471211551)) (node (lf 128715) (lf 16799286225004) (lf 128715) (lf 128715)) (node (lf 64336569) (lf 9020278805920810) (lf 64336569) (lf 64336569))) (node (node (lf 87595) (lf 26883428376) (lf 87595) (lf 87595)) (node (lf 11428729413) (lf 13218600222774) (lf 11428729413) (lf 11428729413)) (node (lf 30722629) (lf 8316174478635016) (lf 30722629) (lf 30722629)) (node (lf 34560402113) (lf 16795500060732) (lf 34560402113) (lf 34560402113)))) (node (node (node (lf 9293625257364484) (lf 206149) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 32397157039) (lf 28508203086) (lf 32397157039) (lf 32397157039)) (node (lf 14919441935) (lf 15349176627214) (lf 14919441935) (lf 14919441935)) (node (lf 17075330607) (lf 7329778860313636) (lf 17075330607) (lf 17075330607))) (node (node (lf 109205) (lf 211325) (lf 109205) (lf 109205)) (node (lf 8739115545) (lf 8456227726056478) (lf 8739115545) (lf 8739115545)) (node (lf 114393) (lf 28366108720) (lf 114393) (lf 114393)) (node (lf 8495820645179568) (lf 8315766188303398) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 18979) (lf 16518886776856) (lf 18979) (lf 18979)) (node (lf 25954184863) (lf 14045636759592) (lf 25954184863) (lf 25954184863)) (node (lf 113365) (lf 5851894024521736) (lf 113365) (lf 113365)) (node (lf 66451187) (lf 14317294483504) (lf 66451187) (lf 66451187))) (node (node (lf 16015909) (lf 28495620126) (lf 16015909) (lf 16015909)) (node (lf 54366919) (lf 17342305728570) (lf 54366919) (lf 54366919)) (node (lf 27577895) (lf 8176261622958088) (lf 27577895) (lf 27577895)) (node (lf 215971) (lf 9023582441102416) (lf 215971) (lf 215971))))) (node (node (node (node (lf 99973) (lf 207141) (lf 99973) (lf 99973)) (node (lf 14914706983) (lf 26889195566) (lf 14914706983) (lf 14914706983)) (node (lf 31325523593) (lf 16518477307968) (lf 31325523593) (lf 31325523593)) (node (lf 61198025) (lf 8314800894396430) (lf 61198025) (lf 61198025))) (node (node (lf 44906123) (lf 213335) (lf 44906123) (lf 44906123)) (node (lf 48588437) (lf 11977602125848) (lf 48588437) (lf 48588437)) (node (lf 15192072783) (lf 14527769911332) (lf 15192072783) (lf 15192072783)) (node (lf 16455422287022) (lf 8385997225615396) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 23360025) (lf 51199006) (lf 23360025) (lf 23360025)) (node (lf 7932237339) (lf 7895064474849310) (lf 7932237339) (lf 7932237339)) (node (lf 23368217) (lf 28371355708) (lf 23368217) (lf 23368217)) (node (lf 125683) (lf 9023439365003302) (lf 125683) (lf 125683))) (node (node (lf 24607805063) (lf 17340704815150) (lf 24607805063) (lf 24607805063)) (node (lf 17331158577) (lf 7893829671742510) (lf 17331158577) (lf 17331158577)) (node (lf 54887) (lf 7329775102217224) (lf 54887) (lf 54887)) (node (lf 34021432029) (lf 17616110385202) (lf 34021432029) (lf 34021432029)))) (node (node (node (lf 18106885) (lf 216367) (lf 18106885) (lf 18106885)) (node (lf 32124526223) (lf 47774774) (lf 32124526223) (lf 32124526223)) (node (lf 54368971) (lf 15421650026580) (lf 54368971) (lf 54368971)) (node (lf 65918635) (lf 16374323247118) (lf 65918635) (lf 65918635))) (node (node (lf 27829026447) (lf 199017) (lf 27829026447) (lf 27829026447)) (node (lf 7664854567) (lf 7472851201331224) (lf 7664854567) (lf 7664854567)) (node (lf 15421268400328) (lf 29974100006) (lf 15421268400328) (lf 15421268400328)) (node (lf 17343763025) (lf 16377276037156) (lf 17343763025) (lf 17343763025))) (node (node (lf 79507) (lf 52528712) (lf 79507) (lf 79507)) (node (lf 32801341) (lf 12530312829992) (lf 32801341) (lf 32801341)) (node (lf 6237280849675981850) (lf 34393341500) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 64874167) (lf 8316179042037802) (lf 64874167) (lf 64874167))) (node (node (lf 14107824679) (lf 16522781974624) (lf 14107824679) (lf 14107824679)) (node (lf 17618139967664) (lf 7895891256059950) (lf 17618139967664) (lf 17618139967664)) (node (lf 124611) (lf 12112897269768) (lf 124611) (lf 124611)) (node (lf 17347443265) (lf 16243326221372) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 39654023) (lf 212283) (lf 39654023) (lf 39654023)) (node (lf 90673) (lf 27701320776) (lf 90673) (lf 90673)) (node (lf 53843653) (lf 14527762571272) (lf 53843653) (lf 53843653)) (node (lf 34020383461) (lf 8316176089247764) (lf 34020383461) (lf 34020383461))) (node (node (lf 18977855382532) (lf 216433) (lf 18977855382532) (lf 18977855382532)) (node (lf 33200369319) (lf 13215362732062) (lf 33200369319) (lf 33200369319)) (node (lf 32940337861) (lf 14527771484202) (lf 32940337861) (lf 32940337861)) (node (lf 34557254377) (lf 9023576535522340) (lf 34557254377) (lf 34557254377))) (node (node (lf 25677344399) (lf 66160252) (lf 25677344399) (lf 25677344399)) (node (lf 17062196767) (lf 17341768297512) (lf 17062196767) (lf 17062196767)) (node (lf 25475669) (lf 5780013451320328) (lf 25475669) (lf 25475669)) (node (lf 61190841) (lf 9023165023965226) (lf 61190841) (lf 61190841))) (node (node (lf 31590276779) (lf 30104666136) (lf 31590276779) (lf 31590276779)) (node (lf 5840189336935760900) (lf 15417623494710) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64344805) (lf 13487288907784) (lf 64344805) (lf 64344805)) (node (lf 67486401) (lf 16798721298492) (lf 67486401) (lf 67486401)))) (node (node (node (lf 27017941637) (lf 218441) (lf 27017941637) (lf 27017941637)) (node (lf 32262677166) (lf 30120394836) (lf 32262677166) (lf 32262677166)) (node (lf 6020685853485730830) (lf 15972886433806) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17074789935) (lf 9018628733160484) (lf 17074789935) (lf 17074789935))) (node (node (lf 14433815) (lf 219517) (lf 14433815) (lf 14433815)) (node (lf 21449081638936) (lf 6767927609027614) (lf 21449081638936) (lf 21449081638936)) (node (lf 108231) (lf 15352406777904) (lf 108231) (lf 108231)) (node (lf 32303731) (lf 9019865952186406) (lf 32303731) (lf 32303731))) (node (node (lf 84643) (lf 13424767036446) (lf 84643) (lf 84643)) (node (lf 25684696735) (lf 26876612648) (lf 25684696735) (lf 25684696735)) (node (lf 49759) (lf 6485212726839304) (lf 49759) (lf 49759)) (node (lf 65918651) (lf 16791205083184) (lf 65918651) (lf 65918651))) (node (node (lf 20630351139876) (lf 41483294) (lf 20630351139876) (lf 20630351139876)) (node (lf 54365831) (lf 8880231464079424) (lf 54365831) (lf 54365831)) (node (lf 61198023) (lf 8317823746088968) (lf 61198023) (lf 61198023)) (lf 206089)))) (node (node (node (node (lf 99975) (lf 202023) (lf 99975) (lf 99975)) (node (lf 5444222897855681574) (lf 30110433326) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 29180138121) (lf 14045649868872) (lf 29180138121) (lf 29180138121)) (node (lf 16524007557320) (lf 6204150870201358) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 53548164) (lf 212315) (lf 53548164) (lf 53548164)) (node (lf 64317077) (lf 14176633770008) (lf 64317077) (lf 64317077)) (node (lf 15192072777) (lf 16247770109988) (lf 15192072777) (lf 15192072777)) (node (lf 15195757137) (lf 6697697108586532) (lf 15195757137) (lf 15195757137))) (node (node (lf 24870464137) (lf 45647406) (lf 24870464137) (lf 24870464137)) (node (lf 25684694683) (lf 7895476791712798) (lf 25684694683) (lf 25684694683)) (node (lf 56994457) (lf 31193878588) (lf 56994457) (lf 56994457)) (node (lf 129781) (lf 6697148158074922) (lf 129781) (lf 129781))) (node (node (lf 15829952974498) (lf 15418975371328) (lf 15829952974498) (lf 15829952974498)) (node (lf 17070641) (lf 7471892081439790) (lf 17070641) (lf 17070641)) (node (lf 118501) (lf 9018624975064072) (lf 118501) (lf 118501)) (node (lf 17626208786652) (lf 14318368225336) (lf 17626208786652) (lf 17626208786652)))) (node (node (node (lf 51712645) (lf 199987) (lf 51712645) (lf 51712645)) (node (lf 25681548943) (lf 32261070906) (lf 25681548943) (lf 25681548943)) (node (lf 54367883) (lf 16522772275296) (lf 54367883) (lf 54367883)) (node (lf 16806894187) (lf 5992633124538388) (lf 16806894187) (lf 16806894187))) (node (node (lf 14179607584394) (lf 209257) (lf 14179607584394) (lf 14179607584394)) (node (lf 8470160935) (lf 8458288505067544) (lf 8470160935) (lf 8470160935)) (node (lf 16522794080456) (lf 16385209588774) (lf 16522794080456) (lf 16522794080456)) (node (lf 6633810031209926704) (lf 8316590553594916) (lf 6633810031209926704) (lf 6633810031209926704))) (node (node (lf 41760395) (lf 54041667) (lf 41760395) (lf 41760395)) (node (lf 8740697631) (lf 14042147085352) (lf 8740697631) (lf 8740697631)) (node (lf 128733) (lf 16247776925758) (lf 128733) (lf 128733)) (node (lf 67497705) (lf 13491852310570) (lf 67497705) (lf 67497705))) (node (node (lf 14105727525) (lf 32263437424) (lf 14105727525) (lf 14105727525)) (node (lf 99907) (lf 15416549752878) (lf 99907) (lf 99907)) (node (lf 117349) (lf 8315624722817032) (lf 117349) (lf 117349)) (node (lf 17346912865) (lf 14319978842172) (lf 17346912865) (lf 17346912865)))) (node (node (node (lf 43851399) (lf 209815) (lf 43851399) (lf 43851399)) (node (lf 8737021481) (lf 33875359816) (lf 8737021481) (lf 8737021481)) (node (lf 62235341) (lf 16247762769928) (lf 62235341) (lf 62235341)) (node (lf 8882986311862476) (lf 16237689075732) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 76435) (lf 199029) (lf 76435) (lf 76435)) (node (lf 8668436978558118) (lf 15414394376222) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 8600134121530516) (lf 16246161070122) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34557254321) (lf 8174478943081510) (lf 34557254321) (lf 34557254321))) (node (node (lf 15281266961550) (lf 13421544225816) (lf 15281266961550) (lf 15281266961550)) (node (lf 17062190623) (lf 13769684058152) (lf 17062190623) (lf 17062190623)) (node (lf 32815701) (lf 9776435043336) (lf 32815701) (lf 32815701)) (node (lf 16937801330872) (lf 8315767530480688) (lf 16937801330872) (lf 16937801330872))) (node (node (lf 16105366963338) (lf 41439262) (lf 16105366963338) (lf 16105366963338)) (node (lf 8036632798268098) (lf 13219137093690) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62245573) (lf 16373517940744) (lf 62245573) (lf 62245573)) (node (lf 199555) (lf 17623895038012) (lf 199555) (lf 199555)))) (node (node (node (lf 13764332424324) (lf 218445) (lf 13764332424324) (lf 13764332424324)) (node (lf 10770410849977362) (lf 32271032416) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 32132931215) (lf 14523470733332) (lf 32132931215) (lf 32132931215)) (node (lf 6597710796859939886) (lf 6696735035905060) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 48050839) (lf 213375) (lf 48050839) (lf 48050839)) (node (lf 25952611993) (lf 12528184224798) (lf 25952611993) (lf 25952611993)) (node (lf 126687) (lf 16795918460976) (lf 126687) (lf 126687)) (node (lf 64349875) (lf 15965226039334) (lf 64349875) (lf 64349875))) (node (node (lf 84517) (lf 15419376713758) (lf 84517) (lf 84517)) (node (lf 13219823967390) (lf 16520352668712) (lf 13219823967390) (lf 13219823967390)) (node (lf 115423) (lf 7329637663262728) (lf 115423) (lf 115423)) (node (lf 17346914877) (lf 8598067143015472) (lf 17346914877) (lf 17346914877))) (node (node (lf 6589011495) (lf 50364456) (lf 6589011495) (lf 6589011495)) (node (lf 14112034373) (lf 8880506341988416) (lf 14112034373) (lf 14112034373)) (node (lf 60657319) (lf 8319473013542920) (lf 60657319) (lf 60657319)) (lf 206095))))) (node (node (node (node (node (lf 9735) (lf 214297) (lf 9735) (lf 9735)) (node (lf 14911036943) (lf 58769448) (lf 14911036943) (lf 14911036943)) (node (lf 11964549641) (lf 7895893671979072) (lf 11964549641) (lf 11964549641)) (node (lf 12674084653025320) (lf 9023435338471432) (lf 12674084653025320) (lf 12674084653025320))) (node (node (lf 73355) (lf 203089) (lf 73355) (lf 73355)) (node (lf 48064147) (lf 66124924) (lf 48064147) (lf 48064147)) (node (lf 8389164117101710) (lf 14523474927652) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32409243311) (lf 9018903611069476) (lf 32409243311) (lf 32409243311))) (node (node (lf 48049799) (lf 83523) (lf 48049799) (lf 48049799)) (node (lf 94873) (lf 12803062133790) (lf 94873) (lf 94873)) (node (lf 8670640303869078) (lf 15349992946744) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 16807938645) (lf 8175853332626470) (lf 16807938645) (lf 16807938645))) (node (node (lf 85543) (lf 24470383656) (lf 85543) (lf 85543)) (node (lf 8740698673) (lf 30097850408) (lf 8740698673) (lf 8740698673)) (node (lf 6345578553394901072) (lf 9018487536109576) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 6849983639570135100) (lf 9023165829271600) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 6836920372497540) (lf 199979) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 23802500751) (lf 25817546806) (lf 23802500751) (lf 23802500751)) (node (lf 8177095005538440) (lf 8459669873934412) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62773995) (lf 8385994272825358) (lf 62773995) (lf 62773995))) (node (node (lf 4866635143709463558) (lf 218465) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 24742807700) (lf 8878439388961816) (lf 24742807700) (lf 24742807700)) (node (lf 30253883081) (lf 17620549042212) (lf 30253883081) (lf 30253883081)) (node (lf 17343766065) (lf 8386546981433380) (lf 17343766065) (lf 17343766065))) (node (node (lf 14868143221908) (lf 48842298) (lf 14868143221908) (lf 14868143221908)) (node (lf 17205419664554) (lf 14589768542238) (lf 17205419664554) (lf 17205419664554)) (node (lf 56988313) (lf 31733897276) (lf 56988313) (lf 56988313)) (node (lf 66448085) (lf 8597104265027626) (lf 66448085) (lf 66448085))) (node (node (lf 7661178405) (lf 14183106911304) (lf 7661178405) (lf 7661178405)) (node (lf 33849905) (lf 8879679292342318) (lf 33849905) (lf 33849905)) (node (lf 120551) (lf 6907837511914504) (lf 120551) (lf 120551)) (node (lf 6886012574028577854) (lf 8317830188539960) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 51718789) (lf 219447) (lf 51718789) (lf 51718789)) (node (lf 32123997839) (lf 27699223616) (lf 32123997839) (lf 32123997839)) (node (lf 11687544482993220) (lf 14522662278152) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 29678157) (lf 6204151675507732) (lf 29678157) (lf 29678157))) (node (node (lf 47000211) (lf 201071) (lf 47000211) (lf 47000211)) (node (lf 5588619561848556566) (lf 15413596962840) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 124627) (lf 14524550246442) (lf 124627) (lf 124627)) (node (lf 32409246417) (lf 8317827504185380) (lf 32409246417) (lf 32409246417))) (node (node (lf 113301) (lf 58769475) (lf 113301) (lf 113301)) (node (lf 17062723119) (lf 17340694551592) (lf 17062723119) (lf 17062723119)) (node (lf 108235) (lf 16386432490600) (lf 108235) (lf 108235)) (node (lf 67496633) (lf 17615036643370) (lf 67496633) (lf 67496633))) (node (node (lf 14107828777) (lf 24467500056) (lf 14107828777) (lf 14107828777)) (node (lf 102083) (lf 7894105623393334) (lf 102083) (lf 102083)) (node (lf 30726757) (lf 6697693350490120) (lf 30726757) (lf 30726757)) (node (lf 67500769) (lf 15970863194172) (lf 67500769) (lf 67500769)))) (node (node (node (lf 70153) (lf 200005) (lf 70153) (lf 70153)) (node (lf 29655601) (lf 32265789516) (lf 29655601) (lf 29655601)) (node (lf 8318658068976836) (lf 15346760698894) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 17349582637260) (lf 6485353923890212) (lf 17349582637260) (lf 17349582637260))) (node (node (lf 55915157) (lf 215971) (lf 55915157) (lf 55915157)) (node (lf 8739122729) (lf 6767377853209630) (lf 8739122729) (lf 8739122729)) (node (lf 60999) (lf 17620550615082) (lf 60999) (lf 60999)) (node (lf 34557239985) (lf 8315628749348902) (lf 34557239985) (lf 34557239985))) (node (node (lf 25461273) (lf 14044985595928) (lf 25461273) (lf 25461273)) (node (lf 25954186927) (lf 16518473613352) (lf 25954186927) (lf 25954186927)) (node (lf 115421) (lf 10188751906824) (lf 115421) (lf 115421)) (node (lf 32831091) (lf 9019867294363696) (lf 32831091) (lf 32831091))) (node (node (lf 16012837) (lf 26885001246) (lf 16012837) (lf 16012837)) (node (lf 101959) (lf 15418160365626) (lf 101959) (lf 101959)) (node (lf 8601235784829092) (lf 8175849306094600) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 207763) (lf 9023442586228798) (lf 207763) (lf 207763))))) (node (node (node (node (lf 71301) (lf 199973) (lf 71301) (lf 71301)) (node (lf 8468059663) (lf 24473267246) (lf 8468059663) (lf 8468059663)) (node (lf 5912387943877872648) (lf 8881880731533376) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 12674084652486696) (lf 6485213532145678) (lf 12674084652486696) (lf 12674084652486696))) (node (node (lf 40705675) (lf 217429) (lf 40705675) (lf 40705675)) (node (lf 32664022707) (lf 7892177451498520) (lf 32664022707) (lf 32664022707)) (node (lf 15187877453) (lf 28362962980) (lf 15187877453) (lf 15187877453)) (node (lf 8460704723606702) (lf 7330466055086116) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 14955029) (lf 51195928) (lf 14955029) (lf 14955029)) (node (lf 8471737899) (lf 8879677144858654) (lf 8471737899) (lf 8471737899)) (node (lf 23374361) (lf 16385214307384) (lf 23374361) (lf 23374361)) (node (lf 25580319066196) (lf 8319477040074790) (lf 25580319066196) (lf 25580319066196))) (node (node (lf 5299825134215644166) (lf 33874049064) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17071673) (lf 6556823522405422) (lf 17071673) (lf 17071673)) (node (lf 17622443342032) (lf 11425702497288) (lf 17622443342032) (lf 17622443342032)) (node (lf 34023009005) (lf 8316180115779634) (lf 34023009005) (lf 34023009005)))) (node (node (node (lf 18092549) (lf 208171) (lf 18092549) (lf 18092549)) (node (lf 32124526247) (lf 30112530486) (lf 32124526247) (lf 32124526247)) (node (lf 104011) (lf 15420844720206) (lf 104011) (lf 104011)) (node (lf 65920747) (lf 13488094214158) (lf 65920747) (lf 65920747))) (node (node (lf 23529856647) (lf 202083) (lf 23529856647) (lf 23529856647)) (node (lf 32797444244) (lf 8879676339552280) (lf 32797444244) (lf 32797444244)) (node (lf 32401365705) (lf 15348109172774) (lf 32401365705) (lf 32401365705)) (node (lf 15195230769) (lf 14315683870756) (lf 15195230769) (lf 15195230769))) (node (node (lf 79387) (lf 50415168) (lf 79387) (lf 79387)) (node (lf 17070651) (lf 8882975679766558) (lf 17070651) (lf 17070651)) (node (lf 47643) (lf 32807643196) (lf 47643) (lf 47643)) (node (lf 126707) (lf 6908804147998762) (lf 126707) (lf 126707))) (node (node (lf 6587436553) (lf 16521179750484) (lf 6587436553) (lf 6587436553)) (node (lf 34544647857) (lf 7895341500241966) (lf 34544647857) (lf 34544647857)) (node (lf 124651) (lf 8385581150655496) (lf 124651) (lf 124651)) (node (lf 131713) (lf 13494536666172) (lf 131713) (lf 131713)))) (node (node (node (lf 10228231) (lf 202041) (lf 10228231) (lf 10228231)) (node (lf 8386960926004366) (lf 33873262656) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 31864494795) (lf 29966235656) (lf 31864494795) (lf 31864494795)) (node (lf 34020383467) (lf 6697145205284884) (lf 34020383467) (lf 34020383467))) (node (node (lf 11415071237) (lf 209263) (lf 11415071237) (lf 11415071237)) (node (lf 25684176535) (lf 11978407432222) (lf 25684176535) (lf 25684176535)) (node (lf 6128983214411523140) (lf 14525355555882) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34557255377) (lf 9023164218658852) (lf 34557255377) (lf 34557255377))) (node (node (lf 16530959) (lf 63014512) (lf 16530959) (lf 16530959)) (node (lf 17062196791) (lf 14180660309032) (lf 17062196791) (lf 17062196791)) (node (lf 104091) (lf 17623919951980) (lf 104091) (lf 104091)) (node (lf 67490521) (lf 8317828309491754) (lf 67490521) (lf 67490521))) (node (node (lf 15490603) (lf 27420301336) (lf 15490603) (lf 15490603)) (node (lf 13578310213) (lf 7895342573983798) (lf 13578310213) (lf 13578310213)) (node (lf 30722597) (lf 8386543223336968) (lf 30722597) (lf 30722597)) (node (lf 34560393921) (lf 17620136927292) (lf 34560393921) (lf 34560393921)))) (node (node (node (lf 9293627404848132) (lf 209221) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 50422446) (lf 30118821966) (lf 50422446) (lf 50422446)) (node (lf 6020685853485732934) (lf 28357195790) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 15195741743) (lf 8174203796737060) (lf 15195741743) (lf 15195741743))) (node (node (lf 77335) (lf 212349) (lf 77335) (lf 77335)) (node (lf 10981929802813464) (lf 8878440194268190) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 111303) (lf 29976721456) (lf 111303) (lf 111303)) (node (lf 9023792654426288) (lf 12666679619622) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 20003) (lf 17343520503832) (lf 20003) (lf 20003)) (node (lf 25954180767) (lf 15420031537192) (lf 25954180767) (lf 25954180767)) (node (lf 66435789) (lf 5992631513925640) (lf 66435789) (lf 66435789)) (node (lf 66451179) (lf 15966568216624) (lf 66451179) (lf 66451179))) (node (node (lf 28598821) (lf 30106239006) (lf 28598821) (lf 28598821)) (node (lf 60658375) (lf 7191381591232576) (lf 60658375) (lf 60658375)) (node (lf 29150759) (lf 8387367857063944) (lf 29150759) (lf 29150759)) (node (lf 198921) (lf 8601235755161704) (lf 198921) (lf 198921))))) (node (node (node (node (lf 71303) (lf 208165) (lf 71303) (lf 71303)) (node (lf 14910508559) (lf 27426068526) (lf 14910508559) (lf 14910508559)) (node (lf 31327621829) (lf 17343111034944) (lf 31327621829) (lf 31327621829)) (node (lf 63296229) (lf 9018488341415950) (lf 63296229) (lf 63296229))) (node (node (lf 53302923) (lf 214359) (lf 53302923) (lf 53302923)) (node (lf 64320179) (lf 13214557425688) (lf 64320179) (lf 64320179)) (node (lf 13040392777) (lf 15352403632164) (lf 13040392777) (lf 13040392777)) (node (lf 123505) (lf 9019315927932964) (lf 123505) (lf 123505))) (node (node (lf 5047131659050690568) (lf 83496) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 5660817894048289818) (lf 7895339352758302) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 59093717) (lf 29981968444) (lf 59093717) (lf 59093717)) (node (lf 34021435093) (lf 6274935689863210) (lf 34021435093) (lf 34021435093))) (node (node (lf 31052357287) (lf 17343526271022) (lf 31052357287) (lf 31052357287)) (node (lf 33849919) (lf 12530331708462) (lf 33849919) (lf 33849919)) (node (lf 58983) (lf 8174200038640648) (lf 58983) (lf 58983)) (node (lf 9024618900871388) (lf 8316592432643122) (lf 9024618900871388) (lf 9024618900871388)))) (node (node (node (lf 70277) (lf 198961) (lf 70277) (lf 70277)) (node (lf 25681548967) (lf 25818595386) (lf 25681548967) (lf 25681548967)) (node (lf 61709003) (lf 8882982927523924) (lf 61709003) (lf 61709003)) (node (lf 61707947) (lf 17611278546958) (lf 61707947) (lf 61707947))) (node (node (lf 11978432910470) (lf 201065) (lf 11978432910470) (lf 11978432910470)) (node (lf 8470687271) (lf 7895063669542936) (lf 8470687271) (lf 8470687271)) (node (lf 16520780028104) (lf 15349988228134) (lf 16520780028104) (lf 16520780028104)) (node (lf 17343762993) (lf 16789594470436) (lf 17343762993) (lf 17343762993))) (node (node (lf 79499) (lf 53516355) (lf 79499) (lf 79499)) (node (lf 97855) (lf 12805191785512) (lf 97855) (lf 97855)) (node (lf 114397) (lf 34418262076) (lf 114397) (lf 114397)) (node (lf 64868023) (lf 8386547786739754) (lf 64868023) (lf 64868023))) (node (node (lf 14103629321) (lf 16522790363232) (lf 14103629321) (lf 14103629321)) (node (lf 34410429624) (lf 8881053681887278) (lf 34410429624) (lf 34410429624)) (node (lf 124579) (lf 6908249828777992) (lf 124579) (lf 124579)) (node (lf 17347437153) (lf 16380765699132) (lf 17347437153) (lf 17347437153)))) (node (node (node (lf 43848327) (lf 220475) (lf 43848327) (lf 43848327)) (node (lf 12869161) (lf 28506630216) (lf 12869161) (lf 12869161)) (node (lf 62233291) (lf 14311929716744) (lf 62233291) (lf 62233291)) (node (lf 32408718029) (lf 13076581087252) (lf 32408718029) (lf 32408718029))) (node (node (lf 18977856170500) (lf 218023) (lf 18977856170500) (lf 18977856170500)) (node (lf 25683650215) (lf 14039999598622) (lf 25683650215) (lf 25683650215)) (node (lf 32939281045) (lf 15352405205034) (lf 32939281045) (lf 32939281045)) (node (lf 32408720081) (lf 6204154091426854) (lf 32408720081) (lf 32408720081))) (node (node (lf 15277104901262) (lf 83582) (lf 15277104901262) (lf 15277104901262)) (node (lf 8470158879) (lf 24460684328) (lf 8470158879) (lf 8470158879)) (node (lf 25475661) (lf 5850382196022280) (lf 25475661) (lf 25475661)) (node (lf 17625267687640) (lf 8390121199556650) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 12805221467274) (lf 32252157976) (lf 12805221467274) (lf 12805221467274)) (node (lf 30789702341) (lf 16517135130678) (lf 30789702341) (lf 30789702341)) (node (lf 61196997) (lf 14311925774344) (lf 61196997) (lf 61196997)) (node (lf 34557248193) (lf 17623358165052) (lf 34557248193) (lf 34557248193)))) (node (node (node (lf 20437077124) (lf 211277) (lf 20437077124) (lf 20437077124)) (node (lf 32262677166) (lf 32267886676) (lf 32262677166) (lf 32262677166)) (node (lf 32132931275) (lf 16247764342798) (lf 32132931275) (lf 32132931275)) (node (lf 6597710796861000750) (lf 6204153822991396) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 40185491) (lf 221565) (lf 40185491) (lf 40185491)) (node (lf 50688695) (lf 7260508821941278) (lf 50688695) (lf 50688695)) (node (lf 126675) (lf 15972895346736) (lf 126675) (lf 126675)) (node (lf 30729779) (lf 13078997006374) (lf 30729779) (lf 30729779))) (node (node (lf 85667) (lf 13216058474526) (lf 85667) (lf 85667)) (node (lf 25683648159) (lf 15420568410152) (lf 25683648159) (lf 25683648159)) (node (lf 48719) (lf 11288263542792) (lf 48719) (lf 48719)) (node (lf 17351060346042) (lf 17615841949744) (lf 17351060346042) (lf 17351060346042))) (node (node (lf 20630354288682) (lf 45636648) (lf 20630354288682) (lf 20630354288682)) (node (lf 60657287) (lf 13769698218048) (lf 60657287) (lf 60657287)) (node (lf 61197991) (lf 8388192490790920) (lf 61197991) (lf 61197991)) (lf 208137)))) (node (node (node (node (lf 75403) (lf 204071) (lf 75403) (lf 75403)) (node (lf 5444222897855681550) (lf 32257925166) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 31327621769) (lf 8881881805275208) (lf 31327621769) (lf 31327621769)) (node (lf 120427) (lf 11701385712654) (lf 120427) (lf 120427))) (node (node (lf 73231) (lf 207763) (lf 73231) (lf 73231)) (node (lf 48581269) (lf 14588952203288) (lf 48581269) (lf 48581269)) (node (lf 11829656495364168) (lf 16383598451748) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 17343766121) (lf 6908803342692388) (lf 17343766121) (lf 17343766121))) (node (node (lf 29173822101) (lf 51207214) (lf 29173822101) (lf 29173822101)) (node (lf 33738815147) (lf 8458426749328414) (lf 33738815147) (lf 33738815147)) (node (lf 59093705) (lf 31197024316) (lf 59093705) (lf 59093705)) (node (lf 64342741) (lf 7330466860392490) (lf 64342741) (lf 64342741))) (node (node (lf 15828877395078) (lf 16518897262656) (lf 15828877395078) (lf 15828877395078)) (node (lf 33849917) (lf 7894104549651502) (lf 33849917) (lf 33849917)) (node (lf 120549) (lf 6204150064894984) (lf 120549) (lf 120549)) (node (lf 17419646130396) (lf 15967641958456) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 76421) (lf 202035) (lf 76421) (lf 76421)) (node (lf 32128196267) (lf 33871689786) (lf 32128196267) (lf 32128196267)) (node (lf 8247326714725514) (lf 17347406002272) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 32823915) (lf 6203739358644244) (lf 32823915) (lf 32823915))) (node (node (lf 14179607584390) (lf 199021) (lf 14179607584390) (lf 14179607584390)) (node (lf 8470154775) (lf 8880500973279256) (lf 8470154775) (lf 8470154775)) (node (lf 43603) (lf 17622160179238) (lf 43603) (lf 43603)) (node (lf 6633810031209914416) (lf 9020278000614436) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 49102491) (lf 54101582) (lf 49102491) (lf 49102491)) (node (lf 17062723131) (lf 14179586563112) (lf 17062723131) (lf 17062723131)) (node (lf 113307) (lf 16385215880254) (lf 113307) (lf 113307)) (node (lf 67497657) (lf 14316489177130) (lf 67497657) (lf 67497657))) (node (node (lf 7661177353) (lf 33874050172) (lf 7661177353) (lf 7661177353)) (node (lf 35395) (lf 8882977827250222) (lf 35395) (lf 35395)) (node (lf 28627557) (lf 9019312169836552) (lf 28627557) (lf 28627557)) (node (lf 17346912833) (lf 15969252575292) (lf 17346912833) (lf 17346912833)))) (node (node (node (lf 52240007) (lf 211265) (lf 52240007) (lf 52240007)) (node (lf 15179472425) (lf 52493384) (lf 15179472425) (lf 15179472425)) (node (lf 31867640517) (lf 16385201724424) (lf 31867640517) (lf 31867640517)) (node (lf 17349582640356) (lf 17612083853332) (lf 17349582640356) (lf 17349582640356))) (node (node (lf 40184453) (lf 200053) (lf 40184453) (lf 40184453)) (node (lf 8668436978558102) (lf 16513910198302) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 8599858840176788) (lf 16247771682858) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 32408707761) (lf 8315216432485414) (lf 32408707761) (lf 32408707761))) (node (node (lf 7824008685366414) (lf 21917356056) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5730834862954798110) (lf 14044563013672) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 32815693) (lf 7328125834763272) (lf 32815693) (lf 32815693)) (node (lf 17625264533688) (lf 12668021796912) (lf 17625264533688) (lf 17625264533688))) (node (node (lf 8245948290253962) (lf 23395327006) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 7473132551373956) (lf 7895068232945722) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62245541) (lf 16785836374024) (lf 62245541) (lf 62245541)) (node (lf 201607) (lf 17624163474492) (lf 201607) (lf 201607)))) (node (node (node (lf 26883461766) (lf 210255) (lf 26883461766) (lf 26883461766)) (node (lf 10774259678340642) (lf 33881651296) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 8389164252632262) (lf 28358768660) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 6597710727469374510) (lf 7330053738222628) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 41758355) (lf 215423) (lf 41758355) (lf 41758355)) (node (lf 50688695) (lf 6768202486936606) (lf 50688695) (lf 50688695)) (node (lf 114327) (lf 17620552187952) (lf 114327) (lf 114327)) (node (lf 65922739) (lf 16240104994854) (lf 65922739) (lf 65922739))) (node (node (lf 10766853) (lf 16518888349726) (lf 10766853) (lf 10766853)) (node (lf 13219822918814) (lf 17344989535272) (lf 13219822918814) (lf 13219822918814)) (node (lf 114383) (lf 8174062599686152) (lf 114383) (lf 114383)) (node (lf 17346910781) (lf 8317004481071152) (lf 17346910781) (lf 17346910781))) (node (node (lf 6589011471) (lf 52465704) (lf 6589011471) (lf 6589011471)) (node (lf 9816541705) (lf 14044576127040) (lf 9816541705) (lf 9816541705)) (node (lf 8671741968485542) (lf 8389841758244872) (lf 8671741968485542) (lf 8671741968485542)) (lf 198933))))) (node (node (node (node (node (lf 34323) (lf 218399) (lf 34323) (lf 34323)) (node (lf 8468059687) (lf 62971944) (lf 8468059687) (lf 8468059687)) (node (lf 14112033289) (lf 8881056097806400) (lf 14112033289) (lf 14112033289)) (node (lf 6489131342348980264) (lf 9023985094289416) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 79499) (lf 209233) (lf 79499) (lf 79499)) (node (lf 63794867) (lf 10878088920088) (lf 63794867) (lf 63794867)) (node (lf 107089) (lf 15348108648484) (lf 107089) (lf 107089)) (node (lf 32409231023) (lf 6486041118662692) (lf 32409231023) (lf 32409231023))) (node (node (lf 6414433838244998) (lf 26212320792) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 50688665) (lf 7261196016713758) (lf 50688665) (lf 50688665)) (node (lf 111193) (lf 15972897443896) (lf 111193) (lf 111193)) (node (lf 25580319073380) (lf 8316590822030374) (lf 25580319073380) (lf 25580319073380))) (node (node (lf 7394316839) (lf 25812566056) (lf 7394316839) (lf 7394316839)) (node (lf 17071677) (lf 17349552955432) (lf 17071677) (lf 17071677)) (node (lf 9022690991124688) (lf 5992768952880136) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 6849983639568037948) (lf 8601228238968880) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 68101) (lf 203051) (lf 68101) (lf 68101)) (node (lf 32124526251) (lf 27428165686) (lf 32124526251) (lf 32124526251)) (node (lf 8177644761352328) (lf 8881882342146124) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65919723) (lf 12663458394126) (lf 65919723) (lf 65919723))) (node (node (lf 23529856651) (lf 220075) (lf 23529856651) (lf 23529856651)) (node (lf 32797451428) (lf 7893826718952472) (lf 32797451428) (lf 32797451428)) (node (lf 32401366729) (lf 17622159654948) (lf 32401366729) (lf 32401366729)) (node (lf 15195742769) (lf 9019865683750948) (lf 15195742769) (lf 15195742769))) (node (node (lf 7612489329617032) (lf 48793146) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 17205419664538) (lf 8459663699918878) (lf 17205419664538) (lf 17205419664538)) (node (lf 111257) (lf 31999188028) (lf 111257) (lf 111257)) (node (lf 33353331) (lf 9019316733239338) (lf 33353331) (lf 33353331))) (node (node (lf 5513169417) (lf 17344202864712) (lf 5513169417) (lf 5513169417)) (node (lf 5769115597764849712) (lf 13217526480942) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 124647) (lf 7330049980126216) (lf 124647) (lf 124647)) (node (lf 6886012574026480702) (lf 8319479455993912) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 51726981) (lf 220471) (lf 51726981) (lf 51726981)) (node (lf 32128196239) (lf 28504533056) (lf 32128196239) (lf 32128196239)) (node (lf 11688643994620996) (lf 15347295998984) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 28625485) (lf 6485626654315540) (lf 28625485) (lf 28625485))) (node (node (lf 7400970914441363) (lf 203119) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25684176563) (lf 8882974874460184) (lf 25684176563) (lf 25684176563)) (node (lf 108179) (lf 15349183967274) (lf 108179) (lf 108179)) (node (lf 32409246385) (lf 9021514951204900) (lf 32409246385) (lf 32409246385))) (node (node (lf 57750676) (lf 58820192) (lf 57750676) (lf 57750676)) (node (lf 17062723103) (lf 23386938408) (lf 17062723103) (lf 17062723103)) (node (lf 128723) (lf 17623383081064) (lf 128723) (lf 128723)) (node (lf 64344793) (lf 8175853869497386) (lf 64344793) (lf 64344793))) (node (node (lf 14105727497) (lf 25004373016) (lf 14105727497) (lf 14105727497)) (node (lf 104131) (lf 12806283359286) (lf 104131) (lf 104131)) (node (lf 28625477) (lf 7331012052807688) (lf 28625477) (lf 28625477)) (node (lf 67500737) (lf 16245742149692) (lf 67500737) (lf 67500737)))) (node (node (node (lf 9808654857) (lf 202053) (lf 9808654857) (lf 9808654857)) (node (lf 15183667753) (lf 33876408396) (lf 15183667753) (lf 15183667753)) (node (lf 106063) (lf 14522663851022) (lf 106063) (lf 106063)) (node (lf 122479) (lf 11429460593700) (lf 122479) (lf 122479))) (node (node (lf 76421) (lf 199555) (lf 76421) (lf 76421)) (node (lf 8739122713) (lf 7259959066123294) (lf 8739122713) (lf 8739122713)) (node (lf 6165082517612825622) (lf 17622161227818) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 9023792654438608) (lf 9019316196368422) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 38679886872) (lf 14594741413912) (lf 38679886872) (lf 38679886872)) (node (lf 25954186911) (lf 17343110479912) (lf 25954186911) (lf 25954186911)) (node (lf 58043085) (lf 7328538151626760) (lf 58043085) (lf 58043085)) (node (lf 32831035) (lf 13080339183664) (lf 32831035) (lf 32831035))) (node (node (lf 28595749) (lf 27421874206) (lf 28595749) (lf 28595749)) (node (lf 20746823) (lf 8882979437862970) (lf 20746823) (lf 20746823)) (node (lf 118375) (lf 8316586795498504) (lf 118375) (lf 118375)) (node (lf 208131) (lf 8319481066606660) (lf 208131) (lf 208131))))) (node (node (node (node (lf 75397) (lf 202021) (lf 75397) (lf 75397)) (node (lf 14914706987) (lf 25010140206) (lf 14914706987) (lf 14914706987)) (node (lf 27030030985) (lf 15418965672000) (lf 27030030985) (lf 27030030985)) (node (lf 63296231) (lf 11289068849166) (lf 63296231) (lf 63296231))) (node (node (lf 44899979) (lf 218453) (lf 44899979) (lf 44899979)) (node (lf 8527424342803602) (lf 8455127409114136) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 13040393801) (lf 29973575716) (lf 13040393801) (lf 13040393801)) (node (lf 16524813900974) (lf 8174890991509540) (lf 16524813900974) (lf 16524813900974))) (node (node (lf 7656974857) (lf 42810398) (lf 7656974857) (lf 7656974857)) (node (lf 8202774059) (lf 13215378997278) (lf 8202774059) (lf 8202774059)) (node (lf 25473609) (lf 17622164897848) (lf 25473609) (lf 25473609)) (node (lf 66448115) (lf 8389845784776742) (lf 66448115) (lf 66448115))) (node (node (lf 5299825683971458054) (lf 42794024) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17331158585) (lf 6767929756511278) (lf 17331158585) (lf 17331158585)) (node (lf 17622443339984) (lf 6696456399899656) (lf 17622443339984) (lf 17622443339984)) (node (lf 34560404205) (lf 15966836652082) (lf 34560404205) (lf 34560404205)))) (node (node (node (lf 9710085) (lf 212269) (lf 9710085) (lf 9710085)) (node (lf 25682075279) (lf 32260022326) (lf 25682075279) (lf 25682075279)) (node (lf 20748875) (lf 17344990083150) (lf 20748875) (lf 20748875)) (node (lf 62772939) (lf 15962004813838) (lf 62772939) (lf 62772939))) (node (node (lf 27824823943) (lf 207203) (lf 27824823943) (lf 27824823943)) (node (lf 93751) (lf 7191376222523416) (lf 93751) (lf 93751)) (node (lf 32405562061) (lf 15349182918694) (lf 32405562061) (lf 32405562061)) (node (lf 17343765073) (lf 15964957603876) (lf 17343765073) (lf 17343765073))) (node (node (lf 15482395) (lf 50366016) (lf 15482395) (lf 15482395)) (node (lf 16794286651) (lf 16513913905182) (lf 16794286651) (lf 16794286651)) (node (lf 42571) (lf 34393335356) (lf 42571) (lf 42571)) (node (lf 126695) (lf 7331016616210474) (lf 126695) (lf 126695))) (node (node (lf 14105727527) (lf 17345813477460) (lf 14105727527) (lf 14105727527)) (node (lf 34544644785) (lf 8880503926069294) (lf 34544644785) (lf 34544644785)) (node (lf 120515) (lf 9018899852973064) (lf 120515) (lf 120515)) (node (lf 17347443313) (lf 14319173532732) (lf 17347443313) (lf 17347443313)))) (node (node (node (lf 10231303) (lf 205113) (lf 10231303) (lf 10231303)) (node (lf 8386960926002318) (lf 50396224) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 54893259) (lf 15349980363784) (lf 54893259) (lf 54893259)) (node (lf 32408721101) (lf 8315626333429780) (lf 32408721101) (lf 32408721101))) (node (node (lf 18969802318852) (lf 211313) (lf 18969802318852) (lf 18969802318852)) (node (lf 33201943223) (lf 12528165343262) (lf 33201943223) (lf 33201943223)) (node (lf 6128138514200037396) (lf 15349989276714) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34557255345) (lf 8390120394250276) (lf 34557255345) (lf 34557255345))) (node (node (lf 5155429569463331854) (lf 66143868) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471207455) (lf 15417615608872) (lf 8471207455) (lf 8471207455)) (node (lf 128667) (lf 17624188387438) (lf 128667) (lf 128667)) (node (lf 67490489) (lf 9021515756511274) (lf 67490489) (lf 67490489))) (node (node (lf 5372024291182003210) (lf 27688737816) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 5840188786643076100) (lf 8880504999811126) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 26511909) (lf 9019861925654536) (lf 26511909) (lf 26511909)) (node (lf 67494625) (lf 16248963387452) (lf 67494625) (lf 67494625)))) (node (node (node (lf 4758337233296296964) (lf 211273) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 32262677166) (lf 32266313806) (lf 32262677166) (lf 32262677166)) (node (lf 6020121941324106766) (lf 29967808526) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17074804303) (lf 8314941286140964) (lf 17074804303) (lf 17074804303))) (node (node (lf 8139287) (lf 213919) (lf 8139287) (lf 8139287)) (node (lf 21449081646120) (lf 11978428406814) (lf 21449081646120) (lf 21449081646120)) (node (lf 126681) (lf 14526162438192) (lf 126681) (lf 126681)) (node (lf 9023792653377712) (lf 8175441015762982) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 22051) (lf 26212367384) (lf 22051) (lf 22051)) (node (lf 25684700847) (lf 16519547359272) (lf 25684700847) (lf 25684700847)) (node (lf 113357) (lf 6203737748031496) (lf 113357) (lf 113357)) (node (lf 66451131) (lf 16241447172144) (lf 66451131) (lf 66451131))) (node (node (lf 28604977) (lf 32253730846) (lf 28604977) (lf 28604977)) (node (lf 52792967) (lf 7261750335934528) (lf 52792967) (lf 52792967)) (node (lf 62771943) (lf 9020686559381512) (lf 62771943) (lf 62771943)) (lf 200969)))) (node (node (node (node (lf 75399) (lf 197927) (lf 75399) (lf 75399)) (node (lf 14914706959) (lf 27694505006) (lf 14914706959) (lf 14914706959)) (node (lf 29178038921) (lf 7895344989902920) (lf 29178038921) (lf 29178038921)) (node (lf 61197001) (lf 11426507803662) (lf 61197001) (lf 61197001))) (node (node (lf 105099) (lf 218455) (lf 105099) (lf 105099)) (node (lf 47008405) (lf 13764315336728) (lf 47008405) (lf 47008405)) (node (lf 15187876425) (lf 15972892200996) (lf 15187876425) (lf 15187876425)) (node (lf 15195757161) (lf 12254094320676) (lf 15195757161) (lf 15195757161))) (node (node (lf 24870465173) (lf 99880) (lf 24870465173) (lf 24870465173)) (node (lf 25684698795) (lf 8458289310373918) (lf 25684698795) (lf 25684698795)) (node (lf 56994505) (lf 28374507580) (lf 56994505) (lf 56994505)) (node (lf 66448101) (lf 6486041923969066) (lf 66448101) (lf 66448101))) (node (node (lf 31050256007) (lf 17343528368182) (lf 31050256007) (lf 31050256007)) (node (lf 17070649) (lf 6768204634420270) (lf 17070649) (lf 17070649)) (node (lf 58987) (lf 8314937528044552) (lf 58987) (lf 58987)) (node (lf 17626208790764) (lf 13081412925496) (lf 17626208790764) (lf 17626208790764)))) (node (node (node (lf 39129733) (lf 203057) (lf 39129733) (lf 39129733)) (node (lf 23533014671) (lf 28502960186) (lf 23533014671) (lf 23533014671)) (node (lf 53843595) (lf 17345795389524) (lf 53843595) (lf 53843595)) (node (lf 8812479994762410) (lf 8390117441460238) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 14177456166022) (lf 202089) (lf 14177456166022) (lf 14177456166022)) (node (lf 7664848407) (lf 7262019845134360) (lf 7664848407) (lf 7664848407)) (node (lf 16522794081484) (lf 15972892725286) (lf 16522794081484) (lf 16522794081484)) (node (lf 15194169905) (lf 17614231336996) (lf 15194169905) (lf 15194169905))) (node (node (lf 95899) (lf 53577292) (lf 95899) (lf 95899)) (node (lf 8740697655) (lf 13217510218792) (lf 8740697655) (lf 8740697655)) (node (lf 113363) (lf 15352410447934) (lf 113363) (lf 113363)) (node (lf 67497717) (lf 9019866489057322) (lf 67497717) (lf 67497717))) (node (node (lf 7663276581) (lf 17347424090208) (lf 7663276581) (lf 7663276581)) (node (lf 34410429616) (lf 8459665847402542) (lf 34410429616) (lf 34410429616)) (node (lf 100003) (lf 7330462296989704) (lf 100003) (lf 100003)) (node (lf 17347437121) (lf 16793084132412) (lf 17347437121) (lf 17347437121)))) (node (node (node (lf 52236935) (lf 203071) (lf 52236935) (lf 52236935)) (node (lf 17064495) (lf 30117249096) (lf 17064495) (lf 17064495)) (node (lf 54893253) (lf 15352396292104) (lf 54893253) (lf 54893253)) (node (lf 34020383437) (lf 14313536387092) (lf 34020383437) (lf 34020383437))) (node (node (lf 40184467) (lf 219505) (lf 40184467) (lf 40184467)) (node (lf 25683644055) (lf 14177439076382) (lf 25683644055) (lf 25683644055)) (node (lf 8600134121530564) (lf 15971283161130) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32408720049) (lf 6485629070234662) (lf 32408720049) (lf 32408720049))) (node (node (lf 15281266963606) (lf 64579) (lf 15281266963606) (lf 15281266963606)) (node (lf 17062194735) (lf 15418152481832) (lf 17062194735) (lf 17062194735)) (node (lf 32817757) (lf 5991119685426184) (lf 32817757) (lf 32817757)) (node (lf 17625267687608) (lf 9023439901874218) (lf 17625267687608) (lf 17625267687608))) (node (node (lf 16105367754402) (lf 33862776856) (lf 16105367754402) (lf 16105367754402)) (node (lf 28641168005) (lf 17341768857654) (lf 28641168005) (lf 28641168005)) (node (lf 61196965) (lf 15961199507464) (lf 61196965) (lf 61196965)) (node (lf 17694791418048) (lf 16386939738172) (lf 17694791418048) (lf 17694791418048)))) (node (node (node (lf 13764332424324) (lf 212301) (lf 13764332424324) (lf 13764332424324)) (node (lf 63013041) (lf 33878505556) (lf 63013041) (lf 63013041)) (node (lf 28105873039) (lf 16385203297294) (lf 28105873039) (lf 28105873039)) (node (lf 6597218146260130862) (lf 6485628801799204) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 41759383) (lf 210303) (lf 41759383) (lf 41759383)) (node (lf 48590489) (lf 7893827524258846) (lf 48590489) (lf 48590489)) (node (lf 108183) (lf 16246162642992) (lf 108183) (lf 108183)) (node (lf 6669628066400871474) (lf 13491315439654) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 87715) (lf 13426109218846) (lf 87715) (lf 87715)) (node (lf 13219823971502) (lf 16520084232232) (lf 13219823971502) (lf 13219823971502)) (node (lf 65119) (lf 6696318960945160) (lf 65119) (lf 65119)) (node (lf 129661) (lf 6909217270168624) (lf 129661) (lf 129661))) (node (node (lf 20630354288676) (lf 47737896) (lf 20630354288676) (lf 20630354288676)) (node (lf 102985) (lf 7895343916161088) (lf 102985) (lf 102985)) (node (lf 62770855) (lf 8599298724896776) (lf 62770855) (lf 62770855)) (lf 197903)))) (node (node (node (node (lf 83595) (lf 207143) (lf 83595) (lf 83595)) (node (lf 5444222897855679502) (lf 33868544046) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 31329718921) (lf 15420039413832) (lf 31329718921) (lf 31329718921)) (node (lf 29153899) (lf 8315213211259918) (lf 29153899) (lf 29153899))) (node (node (lf 10615537167) (lf 211297) (lf 10615537167) (lf 10615537167)) (node (lf 64320165) (lf 15413589069848) (lf 64320165) (lf 64320165)) (node (lf 28105874121) (lf 16385209064484) (lf 28105874121) (lf 28105874121)) (node (lf 15195755089) (lf 7331015810904100) (lf 15195755089) (lf 15195755089))) (node (node (lf 29173822089) (lf 47793718) (lf 29173822089) (lf 29173822089)) (node (lf 25145726619) (lf 8880639217540126) (lf 25145726619) (lf 25145726619)) (node (lf 115417) (lf 31703737916) (lf 115417) (lf 115417)) (node (lf 125669) (lf 8174891796815914) (lf 125669) (lf 125669))) (node (node (lf 15829951136902) (lf 17343530989632) (lf 15829951136902) (lf 15829951136902)) (node (lf 17068593) (lf 8457054507267118) (lf 17068593) (lf 17068593)) (node (lf 124645) (lf 6485625043702792) (lf 124645) (lf 124645)) (node (lf 17626207213788) (lf 16242520913976) (lf 17626207213788) (lf 17626207213788)))) (node (node (node (lf 84613) (lf 205107) (lf 84613) (lf 84613)) (node (lf 32123999887) (lf 48823354) (lf 32123999887) (lf 32123999887)) (node (lf 105037) (lf 17349553485936) (lf 105037) (lf 105037)) (node (lf 28628557) (lf 11289874155540) (lf 28628557) (lf 28628557))) (node (node (lf 75283) (lf 200045) (lf 75283) (lf 75283)) (node (lf 15988452903) (lf 7895475986406424) (lf 15988452903) (lf 15988452903)) (node (lf 42563) (lf 14523476500522) (lf 42563) (lf 42563)) (node (lf 6633810030940430384) (lf 7331840444631076) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 49100435) (lf 55658068) (lf 49100435) (lf 49100435)) (node (lf 8740695583) (lf 14591904996392) (lf 8740695583) (lf 8740695583)) (node (lf 114379) (lf 16246171031632) (lf 114379) (lf 114379)) (node (lf 64869049) (lf 15965762910250) (lf 64869049) (lf 64869049))) (node (node (lf 14107824677) (lf 21246262296) (lf 14107824677) (lf 14107824677)) (node (lf 36419) (lf 16516061388846) (lf 36419) (lf 36419)) (node (lf 30724709) (lf 12250336224264) (lf 30724709) (lf 30724709)) (node (lf 17346904641) (lf 16244131530812) (lf 17346904641) (lf 17346904641)))) (node (node (node (lf 43855495) (lf 220481) (lf 43855495) (lf 43855495)) (node (lf 15183667759) (lf 27702369356) (lf 15183667759) (lf 15183667759)) (node (lf 58038981) (lf 17622152314888) (lf 58038981) (lf 58038981)) (node (lf 16524545476812) (lf 8319474624155668) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 78485) (lf 205173) (lf 78485) (lf 78485)) (node (lf 8668024526163094) (lf 21239451678) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 8600133718083732) (lf 16383600024618) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34557252305) (lf 6486041387098150) (lf 34557252305) (lf 34557252305))) (node (node (lf 17055257) (lf 13423691717656) (lf 17055257) (lf 17055257)) (node (lf 5733016363415923758) (lf 14182002491432) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 59095765) (lf 8172550771186696) (lf 59095765) (lf 59095765)) (node (lf 17624996098232) (lf 6697698719199280) (lf 17624996098232) (lf 17624996098232))) (node (node (lf 12867109) (lf 24469072926) (lf 12867109) (lf 12867109)) (node (lf 8036082504795268) (lf 8880642975636538) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64342725) (lf 17610473240584) (lf 64342725) (lf 64342725)) (node (lf 201987) (lf 17624968783932) (lf 201987) (lf 201987)))) (node (node (node (lf 26883461764) (lf 213327) (lf 26883461764) (lf 26883461764)) (node (lf 10774259140674578) (lf 58784864) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 7825252091006094) (lf 15346766466084) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32409245391) (lf 8174478674646052) (lf 32409245391) (lf 32409245391))) (node (node (lf 48049811) (lf 217471) (lf 48049811) (lf 48049811)) (node (lf 48590489) (lf 7260783699850270) (lf 48590489) (lf 48590489)) (node (lf 126663) (lf 17622162800688) (lf 126663) (lf 126663)) (node (lf 8813030826419378) (lf 16377544472614) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 10280713976038404) (lf 17339227109406) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 13150432353438) (lf 27681922088) (lf 13150432353438) (lf 13150432353438)) (node (lf 114335) (lf 8314800089090056) (lf 114335) (lf 114335)) (node (lf 16807942717) (lf 9020691928090672) (lf 16807942717) (lf 16807942717))) (node (node (lf 14911036971) (lf 53516328) (lf 14911036971) (lf 14911036971)) (node (lf 14114132549) (lf 7895481355115584) (lf 14114132549) (lf 14114132549)) (node (lf 119401) (lf 9023160460562440) (lf 119401) (lf 119401)) (lf 199957))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x826c3526c960972b8828d824cf4260a608f2298aa1821cf4233a607b0bc84de6bd9baa0f283e26d39be67f8c11231583b56d2cbe22dc47a31de89961e85acf0bc8b4a2d6834200b851d1f1c02a00e83422d3851d013cbb21379af601380660179bd26b3878626a87c562adb6e1379af6628c3d66ea51c33a49b8d46fcd8230d4ebf030833d3abceae2778ebd45bd1c645b51bb3128cb90a0c28209f804946dcada3cc51633119be9428cb5a345509711b80b60ec8b4a0d050732ee8cb90a9c2a605a4fcb3198aa133eccfa1344f3f1e187c723087c522ec77a2e589961e948a322e88a22a844df0b9a0821379b6e2ee9be60f79ba9385d1ce41c41a738581a63f291c13cbcf2e29d8f3d412c0ba28250071e187c53ffcbde30d4fd7434919246f4fd302d83393f0c3320cd802a2d283b93eed1ce40b4fb73f090353eccb323f49161383cc4e3148aa1379cc4a3454cfb40b91ce41a4b8b4749049137c4de3799bc611482e68208b8a6b38bc26fb84de8198bae2128e0e2dd8b363fe9b4e3f59bd2018877a0b983360ce809202d9aba0418cfa3ee9bc616a9b820608dea0048e123ed8fb133ec55e2e29ace2f09bee137a0662eb884a3838b763f58de66f185aa33e4ffb0b984423f183062cd8b3a81e4fd70b982de0b89b4e6e084423f183062cd8b3a0cd85063864fc7005801a0ce8b4a0ec4fbb1869ba9386c4420eb4de72e2a0666f4856e6fb8ffa0b9807e0c18bba6f98de63869ba933edb8237a8cfa38490723edd1ce46d4e1b6b389962e59b8e1c18efe38691ba3ee90967f885e1379cbba6f98b3613782e615783361109b4e0f49ba933ec18213d47f709b864d15cc2e60c144df1379bee15bcbc213fc2e682044df6c982e613784fe8219be113fcffa6e3856a6f19baa0b68bd60d984fe3bb8efe3bd9be66fc8bba1d68db632e8c3a3128c566fa9b4e105856e6ae810605e90323ee904a198839d15bc45e13944ff3fe9b8e0d98bd62df8b8a6b384fe30487ee3838e1a46d8fb640b8ffa6e38b7e2e29ace0d98bd613f8c121fb8e0e38691be3f190d2302857215b856a3808ffe20187f66f448071e1808e2f187bd1fdcb8a6b387ee3838ffa6e383662df98aa628877a1e4806220187f61e989ce44a8fd644091fa33e8c8a6f94cfb461915234a8bd62df82da62a8bba32f8c3a3128c562cc9bea6d39b4a3798d3a05e8f4a33e885e2374fff2e29ace21f8ffe6f4877a01887a53ffcb8a62987860238bc61f08ace28c89b5383c9922659bd21e1808e2f187c113fcffa6e38b7e15a9bc613f9b822e29ace0b9916a3ee917e46e8e1a38389922658b2e6f487860238bc61f1887e6ea88c26f98c960f48d2e6d39bea044862e1118d21137db262e29ace3fe9b8e8199bd21de8b9601889968229be22f583668238e1a3bb84de40b8fb643191661e98c0a21f8d2a3208cc26f944df6e383662f582da6b3831621583f200284de34a8c0a45a8fba3ff9fe206844df6b39b8e13787021779fe242881a23f2cfca401608f0d98bd60b691b646e8fb63ee902e425916a0c585de30283f21c08d2a137608b0b9a0872eba08301f8305411d1ce41144ff0b68b8a6b38ffa6e3818237a856613f90723ed91b68199bd22e589963844b8b0b980862e29be62ee830581fd03247490752e2c0863fe9b8e0b9852e1519baa6e09bee3bf82e237a8b8a0c18b362ce8bae6f88e0e46d8fb640b907281f9b2682084fa184861e6d381120ed608315785620cd84526f1607f0b88366159885600284fd81ec33a00a83b181dc9e2170607328ba06b2b589b5433d1c64334ffb0b9a0666f4a06a006804e0219ace148853e6e09bee6ea82e20608dea26581a63fe8fb641c8502184861e1859b4e6f1a06f11183a981ae0666f482e60c1853a148853e2ce8b762ee9ace6e09bee6ea9be606089960b88dea3bf8e1646d8fb641c8502184861e1859b4e6f184460eb60670b9808e2f18305407d1c6407606331a812a0ed4ccb31883b1330ccc22ce8cc905ec2de02784120c6417705d802a05e605f818a05e24b8912537606381794b224694a5817d4be5328922528605b0268bd60c6605704a8aa1814c11e31583b96d2db4a1059bea1ff9bd96d2db4e1ff9b49813cdca13a604b0d783466be60472bd8a3e3e78b15810c2620aa603f2bea01180ec2da0b582de730603731983b180ccc5e344602f3b98ee22dc5ffb7fe82ba80ac27601248572f5831d212c8562768849809c78622b8bc607587c5317cc5e3168aa1808c26609a8049807ca4a0944c1b4779115305cc1a2c88c15806c87624260172be87d6219893e23f60131f58905803c7d62bd894a23f600b3b78f39801c8662324d2331883b9347cd222d28d1d800c5fe2938251192d00e4539201095c3aa0ec826e3198c6a2a8424309589e209046471928a9e1915fff2f48c4633b5ffb07e82720ae5ff712283417fccca232c8b717fbc27a0ab5feb34f8d367e75fe709882ad7f8dace0869b8d7f7c10e0458aa1) (ReplayFast.packedGroup 6 0x2808245447d14e44761fb2bda1f72908b156ccdbfa6c083526cc50fb47c90f987ccede87bce363cc61eb3b7a11583ec2ee83e61e73e4a195874c6ae8746143260a141469d1aa46961e32788a063ac61df3978c1e3aa61db3918f39875cf2e8758eb1850ce328505fef2bf9fed875cca6326a13d874c30e16161cf253a03d872d1fe419d1aa41961c706da0f1870cafe081827a0ae61bf28089fe16e619b1358765820c9822b581d686645b782085522f0854916cc5b228185b586eca7629e864d629cafe62961b7290a1b307d85ee8576073260a07186bca4a09250a747790a586acec66e35bc72b59bc5869c5420a361a309ba095867c1b6012512347c9122273606b260a069866ca3626d61972bd896228e8b0d42fd0c242f619306fa095863d1fe441d1aa441618b1808241861c6021dc61833e68ac62c55b8380b9b81843caee1ada10d85fc6c61d8617b098a10985dc1be090617328789362c2616f2628aa16e0c6de19386521469b8185acbea30d61677f78049858ca4e3ac8a06857c1be092615b3078f2a855ced63cc5b4f2bd8a3e6d361533988eb1853cac22578b0d3cacc2a2dc8c9a3b68f29851cafe851614b02880f1851c6ce7fb61432b489b5420d1ca420500b472900984fce5e3968b7184ecae284dcede3cc507b41e91ed84ccba230d612f1089ee12b3c9822b389b584ac98226d514b2e88cb926bc98226b40ff453914903ec0fa00580fd46fcbde2e891bd849ce2638f8b71848c506191611f1818769846cae23cd6117141864d844ca4e092610f3358f4d842cafe1b582060ab61072939161840caca0a360838208549423d0c242360ff2918c323ae5abb2bd8a3e6ae60fb31583b182cd1f247b60ab14185b9829cede81fcada32b8f3581ec50617c85b96fbcaee39586823d25beb06f828d6f9c76e3a287616f1c1c20a35b8f2bb8e561ac8f496e0c3a62dc4f0b39586823c25b6f06e81ae012507f2bd907d6d3caca2c55b271f58851476d1de4765abb2b28fa62c5511744591de43858af293860e47058a71b882067fb4f0b2bb8ec63d98f0a3d298a347691de47d507f28f907d470c1ee092516307d8249456ce1e38b8b71403d14e403507f2b18f8a2c5507b47c90b93c2cf663b18f0941dc2760ab505328b8ad626c4ccb0448472332504f036902f40b91ce3f650372fd8bf22824ebf3188d152cbcb7e30248570ba8bf63af404f2d88b4a02a8339001c4de6bd8006628400f2e88cbd001db6e6f198aa6e0a07a62a9b820139bee37a84de6bd8b9a6db9bc60fc82d662998ae2cb9b4e0019b260ba845a11588566fa9aba041839e41391c641e915a13e850215785620039b8e2cc8bce2f4833e6f880c202f8e7e3a98a09001cb2e6d398aa6e0804e6fb8dea1379af66db9bc60fc82d615d84fa41f919240e905240d9aba1199bea3118bda0015037041809e82c839d2cbd8aa6e0804e6fb8dea1379af66db9bc60fc82d611284421139aba6c99bea15d809e2f684fa81f8321013c4de6bd8b2e0138b762e78b922e19bd26f99be236ba0aa31588c232f4b2f2cb9bea113a0a92cbd8aa6e09b6e6f1a07a0fc84de6bd82d62159b262c998aa6e09b6e6f185763119b4e1129aba027832240c91d241d8b2e13e4857110845a4589b4d013db6e6f198aa6e0804e21585761589b266e3845a6fa8bd23a49be1215db6e6f183f262a9b821379af60b588566fa844e11684666d39b266ae86222f5809e0419be20e7904e47190360c4834a47048572ca9b6e6f183f262a9b821379af60b58bda6c984421159b4e6ae8622041839e41391c641e84f9013c04e2159be581ec6166ea4857137a07a6bd404f013a0a66f888566ea60f73d08d3a33a42ff0b582fd82dd0363d091c64638ce9215db6e6f198aa6e084de6bd82d60f29b4e11284426ae9b2602785760d4885682b82fd829db6e6f183f262a9b821379af60b58dae6ea86160f29b4e11284426ae9b2602785760c8903647190ae82984ed001c322001839d6dbdbaa6dba0b66d35b6f1379af611198a36289b6d83cc07a01260db2faa0d983bc1262a8606f044a06d1f1c2f21f160eb0058135839cd8e34560e32ec8f31829c70282960df2918a09386cc5638660db02d8341835ca0609350930b5909242791ce464902e40883160c48b2200082fd834c4562fa8fd1833c16a02c8a09832d40e5028f7650460c7503940a3da9415830cbde34560bf367875a13a5bf30479bf182ecae23cc60b713783ca6bd60b32c98321829c29a1ae58ab1379af662a9be681ec3e26ea58ab81ea0a609b98a9829e07a1379af6190a0a562ad8a662ba09e62a50d744e90d56fcc44a0ec58ab0bca0aa31598aa04483b162ae07a6ea8c5618b98aa1379af60b583f2110844e1129b266fa9aba2f6809e6fc8cbe2dd8bb62e89bd26f880660d482fe0c6a0af3ee90156fcdbea6f184de6bd8dae36d84d66f89bf20d487123d096d182ac4de6bda0a76d383ca6ea60a3149828d827c8aa2318aa1)) (q (ReplayFast.packedGroup 6 0x8eec6c687ac26e87a63b72ec8c4a2dc63b344c90d61e763af1168d198ead0da40a63a7290a3958e8cbb61ef639f09d81520aa639b04e82a98e5caca888499b266911a22550f743d92018e4cece299638f43a88918e2c1e686aa38739591eb27391f942ad0aa47a638307c80f18dfc08226c637b1f588f98ddc1f609463733968dfd8dbcbca8dac0821ee63672ef87c18d8c2ba8d7c14e056804913ec0b613e635b2b7a0220a36007251a005146c51a37f6357395a2958d4cbc6401634f07ba0418d2ca6e0a3634728182518d0d106451633f07b82518cec082401632706fa3258cdca62224628707ca2858ccc7d625b632f82c90fa3b18cd23d189ca239632b3128cbd8c9c60a09063233338f458c7c0821ef511f4478f018c6caee0788e5644992023d16317236a18e3d16313057a0418c3c10a04d630b253a2c98c1caca28e8b118c0c20681062ff01d80ed8bec13a0ae62ef09b8ede8bb62f702880ed8bce23e2a862ef3cd8f322a88bb23148cbd880ce0288062eb3358f4d8b9c9fe3ae62e32a588ca02087c18b7ca623d162db0e886518b5dfde04d62d321c8cfe23e61d33b99bf107fc1fe87462cf01a813600a80ed8b2c7d623f62c7877a2c388f8f318afca462808a062108eb62ef90058aec7ce23762b72ec8cb98acc86a2a862af28088fd46aca3e3e78b1d082c20a46a62ab28f8f8a2c362a743b88918a8c7962678886446d0f2446629f8638f4d205cab21e58816267629b07e80498a5cec63d262930aa827a1bb51f347c884d874c50a063615b21988f983dc7ce23960bf28fa05b2b28b11812cc1a26760272ea87bd7fec85e2365ff714185b147cc9fe3ad51df33586ae3d451d33b1a10d473ce623ad51cb02b8a09471cbb22ed8eaa46cc9fe21051ab07f8049466c88623690fa43a4f2b3078f29464cf8685651872bf9ff9095c2ee095517f395a1d145dcbd283d515f01fa025386c2ea3864fc30bb8fc1425c2ee4255157118a0bd453c35a81250c30daa0593f1c2ee3f143130b6831113ec2ea7fd42e30b884f9140c2e214044f70b884f50c6c2da0c643230b683210c5c2da0c5439f0b7839d1e7c77a1e747a71de87a5237caea23749a325e89a1266c97a2664b0b2b98b093d2caee3d2429f2bc829d3d3caee3d34f472bb8f453d5caee3d548e72ba88e5236caea23648e32ba88e142ad0c242a51274539125439d14e4394fbf4718fbd3f8d1c63f8509b471909944bd1d244b50cb47490c9406d1d24065153474917d43cd1aa43c49cf47289cd37bd1de37b512b477912943bd1de43b505f477905d299d1f229950b742d919944ed0b645d510f42d910d436d0b6436501344e90113fdd13a3fd4fe744e8fe542cd19242c509f464909d400d1924004b334738b3144dd1ce4614fef4738fed37bd1b237b4b334548b3144cd15e2cc512f4558b31299d132299512b44d8a65273d12a273512744b89cd3f3d12627340133f380113efcfbe004628f2f5831f0b6831d85ccae685c628b098a22f07b82ad3d4caee3d461c3293a22d804c94e80450772bf9075841c5fe84150532609051860caf686048bb01888b9836c2ea8365bf30bb9bf13f4c2ea3f44ccb0bb8cc9810cafe81060530bba05180dc2ee80d601b2bea019348c2ee34847b71e187b51f0c7861f04dff2628dfd063c98e063433f0ba833d0d0c2ea0d043ab0bb83a92c6caf62c64b132bd8b112c3caf62c3433b0ba83390cdc2ea0cd43330ba833126fc98226f49b326089b126ec98226e487b1e388791eec7861ee47bf1e187bd23fcafa23f4b1f2bd8b1d0eec2ee0ee43af0bb83ad0edc2ee0ed43b30bb83b1240cafa24048fb2be88f9241cafa241490b2be89096bdc4de6bd451f0bc851d800c1f680042b72bf82b50aacafe0aa42af2bf82ad255ca3a25546e31b8a1c17f8c2ee7f860d30baa0d1818c2ee81862870129b6e07a82452c5caca2bd8a3a2c562832bd8a3e2c5627f02880ea006816d89ec07603a6277098a27308186ea0aecafe0ae615b2b88e368568ead7f9cafe7f949b728c89b530bcae22918e363ac8eae3cc8e5e30ba23d26dcad626081d626d626f29d828d89ac7da28249b739089b5899ca463e18c323aa626309e86e60accafe0ac625f01a80e9896ca0609262572be87d628262530da9ccd893c82628259f71b8820616e51e726599f5255caf625550f745390f5447d11e479614f2bda14d892c1f609351170c39e05205d11620549572b089562c4624738d8eb1890d07a1d3623f3b68ed62dc623b29e8a9e3ce61d738da1d5879cac68796013343a01147bd1f22bb91ee3d262373988e3617c8eb188cced22bb869a3958f4988bce6217f8eb988ace36889c60a3ab61f72bda1f5804cafe059a011267c97a26761f72b1a1f5888caf62c5621f1f38819850ca3285061d7182a1d5886c2e615362173ae8be628262131e58815875cf8687543071538306154620f2e88b71882c50615362070e49b09880c97a06489a10c1c0860c161ff) (ReplayFast.packedGroup 6 0x3f3cafe5c695de3f39729995c8d67ff66530a695dd993cf7e3d99775845ca862a0a115992d7463d8974d62cd91e6768346659588762183920de992d621d8b20df9885991c06e03c66432faa61998ee63a65358b762d989998fc0aa0ce5a176859a0598ed91e3be993598dc3360cc8bea02a98b16a8c0aa0cc58b762d8efa62f5a9702a9a5b2fa833967ad9ea6969a6a3bc9a49685da163be9a1d67adaa23be8ef66a5595b65699ea63f837665b59eb0d7834664b595b64399ea0d499595a1c61e680567b3358cd259e56675a18ce65bd559b02580d91aacafe1aaa63656686b259946ab2bf95be5a386aa5aa66371ad86ae567663356696820b09525975e5d698c86b61a796b198ccafe56f86a2568662f181a24582be0ae979662b2bd970a3d99705989ccd26a766232bfa622578c68e1a0867a57866232bfa6225e3867657d66232bf866e19f9609987ca862a089f627e8afe19385be1be661b0ce80362dc66171ac869a57e572f2bf972e57286a65d36613026a5c5983c6965ed660b1a786a258766072fb8339980c6f61bc845216f587b3e08f6e3de987997fcafe1a2868619c960997eca822bd8a6a3eb8e363ce65f72be8afe042a59997ccafa2bf817597bcd4297acbd230365e7027842a97165af2bfa5ae1be65e302a8049674c72e6744fcf1a5974137bcdee3f365df1ac947d976c6a656765d72bf966b59a968e1a99599974cbde2be8c4a3608d11973c22203465cb17b8251971cbda0c665af96b86f55c6cafe5c665c3042816d96fcafa3188bee34965bb17a85c196dc11e34865af2a18a8296b65b33ae8eb2307a12596bc50619565ab5b196be24596b9969c31a968cc0e967d13a410659b028816d965c60285765934eda58f50282c24e0658b2a18a6a0a3658714b828d960cbee3f4657f2938eb96d8c3760e09b6103dca4629380f595ec11e11b83b195dc0c202d88fd95ccc566fc656f11f83b195ac0da4368fe9891cf8e89165673398f4d1b8c1661b8656328c8ad238c89ad957cd061f888f98bccada8bc655b20c8baa01d87c147cca4647c65572808826091499b2858999954cba22ec8ea9953ca1e2478b09952caae2c263c33b4a3c1951c2061b582b5950c92633489c23d189c62728b0a8d088d9270d1fe480910603f88da2708b09911e44661d653f11383b194ec1c226c65376e49d4273683626be5b936e4834a0de9b296e4db920d39ddd94cd1a6451652f2b48ada40164ff2ed8bbe3cb5b136c483760d7838e6b55b1393f83820d49b1193fe4fe6b75e3f78f9e7e75783be7b65e3f78f83c20f59cfd78fdd1e0f29e3d94acc628fb65271fb879d948c55a947c18a147651b2ee8f2d945dea60f29d99944c3520d79d11943c2c24b55ef322d896d745dd167bc9d760f79d517bcc3d60f69f65745dd167bc83e27b3650b2ee8571941d4724e382c24f065031138c620eb64ff0da9cc513ecbee13e64fb2af8a2a88864f74ea89324e661d309e864e191a1d20ac64e328081fa080a4e223f64f32aa8b0993bcaaa24c8b0993acaaa24a8b09939c15e938c15201264df2b589ad8a9e2a645064db29888d943dc85e334889243d8f45935ca7629e8651934c7e623f64cf21d8049932c9062408a022a682b928bca2e214637f01ea37d722db3a0859c8980ae49e0ad82b2080a029931c10a05c64c30bf8c0e44e902992fc2622b7828d92ec6ce1db64b73b491ed92cca9623264af1b3827a19364ab09e82b1929c9e2280884d928cf9681f649f09c81fa0ab649b07ea145925cae2924c2620a3648f30380da922cfe645c648723d896d920c85e238647f3b7864d8a6c2028a6647b1b682b5414cac241464773b38c823c3647305982b191bcb5a32f646b099828d919c26e0a3499b2ac87962665e970e69e95918cc923c3645f0ef83da0f59e81916c3ca0f39edd5c6e45a5c686b61a895e15c6d5c21a99719916e4561a686b257164571aa86921ab9609914c08a401644f2ac89a1912cbe62f88a09446cab2224911a268644756482c259764072e9a405910c3ca0f59e4d90fccae04d643b39591ef47b8b096a8da9a3bf9aa190dc7962675fc332487967f06433193a036191508f4239205414c95e2c647af1f5894e21441d31eb81d241463df30c86068f58eae27f8e3e214a3de21062e33918f2d879e1e62b1895e32ba2e281f642f32ba00590ac5fa398a3d547bd1ee44f64273078ead908cada32b88c9907ca4630c8841906c6063ab641700680ed854c5fa85462a3285a2a1004d0da00464133358f51903c11e01250970479095902ce363ab64072e88f2d900cbfe1298d7d8ffcb32431507331590718efce6217ea3be1418eb68fec55215380862eb85718fdcdba2c363f33e58e361d9a3e38f88f2d8fbc1120ec63eb343894624063e702aa25d8f8cdae3ab63df01d90058f6c78e2a863d73e8a0fd8f4c4d61b287658f3c9da23e63cb1e59f758f1c3a20c980498f0c6a28ba45b717e850616d63bf27889de1b1a0a9))) (q (q (ReplayFast.packedGroup 6 0x915869e5e353231aa93224c9a5f263453274c8932a50b932697c954a5568dae138555b27d89d63ae554b63783d263a532b4c8932a50be5f263853231aa8a862a093224ca86529ae9a214cac6aa1d4a5ad4c8c13a1aa89f227d89d64c8932a50b98b610897b6667a5ae55299ba3aea2469548dae2fa8cba3308c3601388c222d8845552c13a1aa98b65ed842266589f627583e2641955a3ae542f4c8932a2be89f627598fe347532b1aa9326667954a2be8d9e34753271aa875a96b53231aa9946639932250b88d65108cd250e8db63729a8266a83d268c53231aa932269a99ce64583ca942994d4c8ca8229a932287b93262bd977297f97814c9caf657297763dd977d4c8c6aa6518a8229f89f62bd89d63ac8eba3078ba638d8e2636ba62a31b94424c9a63a3d882e64c88b714c9d3264ca8b71651cafa27d89d63478d9e63fcd963ae58e71aa98b76709a520f283d264fa50a6a4572b3daa625556cbea2eb85720058339552c42269e552b3d0a6511aad8921aa955a54aa11d1aad52a2a18a8229a828e04483aa193852e1aa9a2269d83e264846ab54a955a29a8a860a38a8204483aa193852e14d8f3a845a5f294a81be1d798b6552972a1aa58b72bf98ea6a4842e0a693b9552c3e2631993e651842e3bf9549586cafe3f3a4565c695f5577c52e193555b54a8a862a08a6a044a0fa0ea864e55698fe0a3852614da69d556ce462a18a822bd8afe29a8f360a381be14d99ea606961a0b0955954ad89254a875a136552b6838ffa29a8a823cd95de98e82ee39189fa275811281b83b267f804e1b1859609498b6685837a0889529577da0e96f8ffa0bb8e46044a06e67f86c616595de5b398e664f5a0f0bba06e18ba5f2683875a8675a0f04483b22ce82ee81b862e83e8a7e27d8a6a275a19e1d483063ae8e42822854a01e9a0e95684e204d8dc62325a0f27c89fa683619f2bf86fa17ca61d683c0c60bb811201e83b22d7a19d624c11283e550f36d84ed391d50e62499d2391870213b84da36d9a0e962a69199ec2f20bb865598ae62a66583ce692662b0f283e266e65fb0d2991d828cc6e2dc50c30b690c1656d89a647834e659550f5438e466a39959683ca862a09a0d6a6ca862a085226835a8f2a18a8229a828e1499a0f1938446195595b5438702136550f5438e461c08a8629aa0a265659ff0cd996f2d283b1656ca862a08afe1938656165a6a164bd9fe65383d669a550f64b950e2a18a6a3a7995a14e828d543c60a2bd8afe54395b60af953d543cafe0b182ca54358bf65398be9a99a8d545c3be6474e472bf870254586f217c8e4564bd92e1cd873a67f592f676874a69a5893624873a1cb9a1d624da061d19a69391ce46674558b69299da0f6991d391d58a2bf870254586f62a08a6a1118e4662498fe3cda62a64558ff370a5f9624ce461c0a679391cafe1c0951662486f6111958a63f8e4664ba68298a995f69a99ce0f2994d64bca8229a992e9628f3164bc9f62758f1e3ad4e4727d95162bf87021bd845227c84622fe86f2624850e0bc84465628a8229f8a6a31ba69e6578f36391a5fa2dc8dca64b595f5458afe1c086f61118a7e2a0846231b8a6a98a99169a1a12664bc04200987862328135645da6a67383d26a658ff27d89d6645558b2bf870254586f627d89d6674989211498fe562991714c8eb563fd5161c099d26248a8627d8a6a27584ee0a38dc214d8eb1562d58a63f992e0d2996d63fc3660df98fd562d95e68383526455517545958a9aee6ba69d9fe266783ca648a50b01fa5099aec3d20f8999e64881120eda6b701fa6b32ce8571562c70e545c702688a6225459a221c69a05548c1120ea551717b8af69ac95160b1868e56255172bf951619e95219accaf62bf82ca0af960219e96559abc5969aacbea0cd450337a850198ae62a3dc8f7e5c566a72eba6019a8c46a1be669f27d89d63ad660301c8571624c9f627e8afe98058876219892645669b44d9165624d8920e09a0d9a5cb4a32f66932a08a6a3cea68f27d8af62758fae3708eb59a2cdc613b66872bd8dca3eb66832bda67f36d8fad99ecdae13b587f61f8f7261c667723594dd99cd89a0dc991d99bcbee0cf666b1b48761962c536962666702a80e9998cbea0cf59d399887366746663676873e681665b4f9867651f66232bfa622996a616997e60e587665b9888afe57997965e1c6a65e166372faa60b02a833d97fcf6a5de554b2bd8afe5dc95da0b095495cada06647834a0df837a98d9965577cafa5d2982a3399801570cafe577972a98295c196ecbee0cd58e7686837e0de9a8a6a598b9620d8d6631837e0de98e66a598815edd7b610a841663457b76328422655576f65d9a1a0d2993d5d3c9f627ea5b95cbc0b60cc572b5ca95df97f95dd5cacafe57095fa1ad97b5570cafe5d3972e84595c15c7d5ca5df542f2be942d572cf623d7976d570d71e5728682570571f1a386b25c755df2bf95de5d0868e57155df2bf867619e95dd) (ReplayFast.packedGroup 6 0x5c6ca3226c56ab29389861e28e6207d8a095a8c60e844569b51486555a5d28e2dc56931b2876d5a1c3ce795961b04483b557eca122c2511f2ad911e26855f314c864557acabe26c55cb26a87c1570cf666fb55af38ca1393c4cbde3168b713c1cf062958f11562cc8635e555b0478c6295b554b51487614f4c04e4c88e4654594524f48761545d54a54599960f59905545c3c2545554b676990e0f29981514c11283e86ca7f853d318193213f3e6726764f3f005802a04d4e475628e460f583e267c4e4764383de64d4a6b5b495a61ac96951aac0822ed8f3d106cd0a3408b71013c41a01386aa1188fce6948a6a4f4846211199c23918afe1d49a9a148968657e53d3114846265d8afe686969a4ed4a6b01386aa11484623f3997611199c2694841a2bd89fa2758a6a1b28752686969a4fca58e187824a14b9a013f3c04e1aa8fce2be89fa275932213587524f494520b0954a334a15e4e7554b27e89d685793a9514cfce01393221358af65148cd253d54532be8af653653d34c8804e1358fce2be8afe5148cd24f454532bf93dd4c8ce462bf93c629ace462a18af629a94920b0828e06f9391106c04e1aa84621118fce2a18af629a9452135841a4c8828e06fa58e552441b1aa94521d4875a01384d6118845e11184523f3976e56b8a8229a841a65795c2556942e3cda62a5408d3264d55c32be8af62358b06536555b556992956bcaf66578f623d794f5554c662941545313b804e1aa8446554a62a118932236e8db66579452556d9aa0f29a31514c04e1aa8446117841a2359451106c41a63454533918afa2bd9451554c04e1aa84461188e464c8845e2be8af6641991e63183d264d84ee36e8db664a995e23594532c197fd4cad9ce0f29a694c8da5267083ca64f46ab39194522be948a4c886aa01394524ca844a638844e69e88d669b8dba13b53231aa93226829a220139a760f8a6ba6a699214c8ce4651486aa013932a110996a4c893f5514c04e13586aa6888fce4ca844e1109a7a65aa6ba51493226a39a09514cafa5008cd2503532b6888a862a086529ae4fcf3f38afe514932a4f9545327e89d6965532b2bd94fe4c9c2c24ec53230d9834a0d89a72648a6a66274fcf391949d1aace464c9949e4c9932219a804e3918afa2a18a822bf932a1168456110865263499c21aa8f423f386a6673960e37288d666a532b4c98e464ca8afe4f1532b4c9866a39189f62bd89fa1a9932a84585c25ec85ee0b095514cac6b251253274c8866a013932651495ae556974e4ca86a61ac94454cac66a556974e1358afa2bf95c2113932a56795ea57c95ca334875e65d969a686532b2be8afe1a6932a57f55cb2be8afe57a972a57c55c319a974e6558afe4ef8af62bf869a15aa506180998d556c4d62bf845a1158442670955a63455af514804e4c88afe56b845611098d20a693e556bc66a5d395ae51f869651954532bf94524f994520138a862a0866a1948442112a116570875e519829a58655c3514804e2a18a8219a8652110a1164c984d66a389f627595c25ea96923dda2465eb55c357095c9586d8ca15a98d5514c04e2a18a8219a8652110844a113a1164c984d62be961a1ac96a25148cd251756a30a698ed5a6c3620d2836662e993e9a99a895a4d97a68793ee0d8834a0d998bd586cafa2bf93d22bf93be4cacafe4ca93dd572da1e15a99794cacf6a3349a9e65d875e15a9a194c9c04e135932219a8afa2a18a822bd8afe4c9a116194844e110932a572964e58d95ee334997615a860668655cb2bd86b2516532b2bd94fd4c9caf653f84d619a8afa2bd8afe4c9960259396361a68cd257b974e116844267053272bd86a651c53232a18a8219a83961949326186932a977932150bcafa2bd9ef14c8ca862a0866a0e586524c8804e4c9861a4ca829a1069446115974d4cacafe4f053274c9942e6379a064ca829a56b55c327d89d65418f76891950956bcafe4f9532b50b98de01393221358a862a0866a0e586522bf932a1169a52556c29a5568cd24f7555b2be8afe4f4554b2be8afe56e8cd256b532b19a8afe5d3996615a932a976969150bc04e4c884d619a8afa1198456694974e6599326681856a4ca96a25aa8cd25a6532b0d8834a0d9989a647a6a668e532718193232a18a8219a839619489f627ea6224c885f21705323391804e2a18a8219a83961948afa2bf845a115841a1aa861a69484ee52786a63d0960e69a88d63729a313f3cafa2bf86a65838cd258546ab2bf829a57e441b63783ca0f498c694298e9013d3222a18a821aa866a19495c23f385ea5d3a5f20ba89f627e85ba143a5d64c99882106998e641837a98a837e62399b20138ba2990441b2a18a8219a8652975841a651932a02a833a2fa942e186941d50bda0668e837e647532b621932a0f2989a0de9a054cacafa647993e0f4861a64d97425cc8dae334973d4c9d3222a18a821aa866a19495c23f385ea27d89fa16e8a6a9614fcf2bf971a3f3961a)) (q (ReplayFast.packedGroup 6 0x9aec24209281f286347b72ed87b59a8c4c21d3669f41e9a75918caba199a4619a4e1ca10e668721691297c1c4ca7c1621324ba211252ca3a2528b0d9a0cd0e240667331a8879994c9ca7fe5a1f3b7826e687850662486551e4c792380989d990c3be75b6057815825598ed00206764832aea48119fc68e19f97a51a1c68e1a197755e4d7921ac981d92dcece2aea4b51fac7ea2fe57b398e97b21a397c998ec6761a9981d98ad0360cf66277649f4e0d29e19621cb662d7878e62148771e388766db57af2d4878a2d7878e5eb6623042a61f02881698d4c08e8d4661b93f87b5985cf9a1dc6523948854d97fc10a05a65872ce8b3e3ba60732b589be81ca5868c765f30cc833602f903591bc2862a860272efa31d729cb3e91b4a530f59da1225cc560ed488f2238a522255ad36b49ca520ac82a80948ef23b8aa1977cdf23ba65db02880e9975df4e75183826e55ad308682226b465cb0869cb596fe4d691943eb0e683e996bc06a8f1633b2efa339965cece3b197c9962c9d62a865872ec8bb626f5ca772982166e55b6324b94ad555c6625554af32bc9b6195bc85e2458ce62708f51955cc560eb6543245a4f15a6c5365a6864d8f1c11204d531b0bb968a4c6a3c594fe53e1a986b65ce653f5f2869e5dd653b7a29e4e0f59d09947c7e6242650f2b58aa1298c162012488b4508a6243b8889937c92a4e564db29c8a9a0a35a7b2539a79933c7da2fe64b792086620e6a4b5920cece9206077277a07507fc26607f64b742a8629920c66291864771418646152a45b044807e04d6457135876d6fec94e6fe643706f98ad908c1d62b5a491907e30e81063f3098a3f27f963fb2458ce67f563f30ac810a0616333213a33221263933b191ed862c1be862637f292a33701a85c28cbc0aa03c62ab240890a1f589758a1c2e615254b324a94b187fe1fe4f7625b0e68629891c6a692d61ff53d82c24ea55e357895f65825f6f005801a05a5f2b13393813d2d19e468a0b243b8f4a295a3357c8dd2265d9e41187df3e799861e7c65c277189c260f29c3d794de527a49f2a1879f65794df227a086167945f23188861a7c85f0b1e289862825f073228d7936fcdbe7c28daa7c44dbf36f8db27c15f5b278a285144c44611085c1063c51207a818d7bdc9de8965eef0bc82ea16f58d307d98d20945c9b72687221c39cab7b49ee62659c95726dcaa1cd9ef672689967bb5cab72a9f5a2659f6d87adf667d688827d761e7276a1fd7b2deca1cb873e7ba5ecb7b287367d05ebf7af872e1c6873e7b35ebf8799ebe1cd9f2d879c7221c39eb957dc67657d61c721488462ea9005867c0a2863c06a03c5a9f5d38ad628d9a9d857c2660bc851e2d9a02184ad4fa0b193e1845d3d60b194e581bc93224694d97bcc97a2ac9129787c1f69725bfb343a3796dcccd23d4a18e9205b63097a3916ccc55a1528df614752e7055a0194b8d2e24b980496cac67619f94454bfd2fe4c080496c4c1f203882456a7da9e2efa37e1ef5a9f070a0696a6c6e67fb5a93871a0956a3cad609b9a8b075828d69ecd0e80f5a771969a73132874d69bca3a2528b11688c3a204d5a1f1b7a1e9685ce022b29a15686c9da2c45a1728a81d684a5a0f08186ea7f95a0b2aca435061c202061804957dc66e19e95f5680d37e0b193a567fc2ea98659f30baa64167acf6a95059cf2aea475670cf9287959bb3d7a32d205ca1620551c72e891c566ccc5632f599f1a0a615665c37e6d851df39591dd663c1fa0aa597b276a55565dc3be916596b181a3f1474cf5e47455fb2a995f9572cbbe57255c33b195c1657cc6294f59570bba06d651c1ee85155eb28a95e964fcac68aa5937334a4da3d3592324189021f9a4cd645e17224d91464698d7d466c85e466590f09e8afe3b78ada2a858ff09e82a963bc65e91d58eb1238d15639cf8e638ce363cb58d72818eb5634c9de16f58cb28ca4dd631c1be84158bf009804204d58bb2b7813543dc91a43d574f2b5974d62dc6d2127589f28a8abe26b588f11887694dcd3726cc836a0e09ce1621ceea2a8588306fa4655edcafa4d457af34589095eac0262d085715d0d28e0b092195ccca9e3cd53736fe9e1e0d39d95453db125d0914e73683726ca4ec341f8f8e2d78b421818e361dc876a3cba0ba3ab84a636b866a31c8ec22a78cbe82588b606f937294393694dccf8e1818e363ab8bfe41f878e2d78b662db878a2d48b425a593725eaa0b25cc8f4d5eacb5e2db8b662d48b425a5878e1e2919e35d97333338cd223e92794dccf8e2d78b662db8b522d097324dc463718d8aa15e3c6d21db577f514876d5dbcede3cd53532b8878e261934b09b8ede2a85347243973e5db9346245892a4d253474d4891e4d1576f1e1878e908574f28da5395d0db126dc9d1e0d39dc55cfc7861e2a41d5a5cf5a2dc96963dd8f823da937a4d097332dc860638d8eae84e97324c1a49685ea51e8fe573338d8ae23cc8a9e0b0a09606f92dd5caca322b589b1) (ReplayFast.packedGroup 6 0xb2a7596fbc6e619359179a7a231257ce361828ae2257a7963ce495f41f8a4e25794ea061948e13294f22b8928249f8c7232c8be23c599167fc898a41f8186523a1162bf826282759175398a4e3db8e5e3ad8bfe30994aa24d991635f8a56467a0b26fb94568458206841a00281081ba8524be33cc8eae3ac8be288f41870618ae24a0927e04ca3ba2a18a9e099828685996a18eee192061618307c80e280741874a0927e4e8818651b8ede09ba84a4f582c25398af63e6a1825db89d282741874e881864f5907b0b09aba539418753c8ed241e895e53a928249fa17a925812e04c94568fc818639586da810943204e8cd60e684b29a48f5541ed4f28ee946e1a686a641e63bb53c928249fa84a4f586b28ee9455a13e09e5db684b92586ce04ca3f141ed3d685e94553e4d07a88c495f32b8ae225794e638d8f3a3cb8a9e3e58f91a11dfb675ba8430f39e893e4cf92523675b41f94e5670e3a60af93a13e4c2ca86493a1257c95e32b8f922b18f363cb99c22a5a759a0fc946801a2d2957a83b32a8b71a0dce3e2e88eada0cc2060ab63b31dea3b1a0bc3b21b283b5a0ac46623d8d1d2cbcd522cb682702a883a03ea64684481f698d60a31238d1d606c46e2fa8fd1605c9862628a8a2a3a0a1565d596605981e3d79819a08d3a250180ce52a681f2ea87c13f5c882200879d384c9961e88fd6384493b34d88d624e681b27885a2a05c8560cf80be28260af82b82fd8a4e2921be681300a801a03c680f00a801a03a680b2c19491a01e5da028a28a05b680308f883e03e4b9b2e6805e0bf50570518ff641567ff2e182fd9fec34a0bf67f73d98f0d91cc6da91c582b82c90fa33488e20a698299fcc0a293167ef098a1919fac16689d6383092a3820905b732469b714f3d4864f382c653167e70d3837277363339f6a33225d5a0368093919f8dbbe2039f859f7c7da213403f00f802204d67db2918a3e25d67d701990ca322879d21cc87224267d300b803a05c67cf215833e2fa884d9f2c11e0ee67c704783a99f0cb7a2f588123558c0d9efcb82430a7bb1e7a7b743290319eccb9e9c55a8b2b59a899ebcaca92467ab31983b59e9ce368f867a392581ee06ea41d9e7cf5a9e6cae238d8f329e5ca9e864674b090825206e89ee27e81f29d263db2bf82628f667936a586fd238d0fa82c88e19e3c5ea1da443f0c3843d994e0b243e8ce69948f459e2ca3e2c767873158c4e194678323e89021f981699dfca4e3ac677b02784020c667777439d420d79cc99dcc2620ac45873958585904cc660eb576f2b8976d8b7ce563dc91ed239c68a90448e323988e2272a2dd857c80e1e74d2318b8d216cac60e95f5a971838a4e07da0028418e62870a15214d9a9616f586f31a83b1604c26e04ba431058c162947580f07d8e6217f9eed5fad7ea3dc8f7e61b57eb6038f6260457e75f98f623df97e96c4caae3dda0f16b3c26e85755e36ca95e163bcf7a63b51c729191c5146ce661465a0b2859a09663ca4a6c4427309c998d1f1c5aa11a862e1f19ace0ee63df291a3dd8bbcae28bb4f2b3e18f298e2caee8e258ef2ae98ed9dbca329db63231f289ca8c889099dbcf8e38ca1518b9c9da8b9676b17ea19b1b4a199850e1423dc8f8254161435278f6a5255847070a1415f9d7e63dc98459d9cc0264567633098eb93c3cec63c364a33b7a4a164dce3684e582b3d489ca64d58273078b71565d59660a8f7660955973da8f6260855939d895923dd95959d8cf6a3d8958d45fc5d245f675f805846685b651f219a51d44cd66e04f96bd2b3ca322b34e0b3818e0a44c675b2ef88c99b2cee633fa6c99d5c036010878a05a88fd9d4cfa218187659b2cafa21989469b2a159994c91699467331b7a7326e063db261a3d99d3caae3c3674b8088aa19d1c91e52262870bca2859d0c86624050d340090d19bfc98e262851d83ccece321a6fd0e8c3a283c63eb219a3e99cfc13e538673b8278f39298c8b622a88f9055c156298673795a879d9ccc32a127672f432916993cd13e93c41ff06d81fd85bc86624fa37981ccb7280ba16d784ce4a075a0723cb5be36f89d860d39e11859c9ee07ca1659cac7e2282464b192829d95bcaaa95b6347277a3458b6c2828b680499c9c6b65d167232ed900599ec26e99e660f5e1a60e5e5671f0158b920bf55cb02295c99c6d0b6410418f06c818d9c5d01a0bf55370d6a611549d52604f95359c4c2f20bb86459c3c0b60cf670b0e884a19c1cb4a32e50ab0978ece1a7839a1988c8618a90aa3c367032d88cb99bfc6623c366fb0889b419bdc0a201266f3108839d5dac0560bf57575d587965da427f53b94b61e594cd063c27e06366ef50f84be54066eb0718241803ca7280366e72b798819b8c4c2132940d458c5ee45866df2b298819b6caca91966d702d81691e4c8861e48f019b4d38612f93a99b3c26e6f166cb2798aa1686cac22509a1a85666c72508b119b0cb72327886a0e98c6d9afc4ca56257871ac9785)))) (q (q (q (ReplayFast.packedGroup 6 0xa23c45a981688b28285a698a687f2f5a87da21cbd230391663ee841643068832f5836aa1fcc0e9678179823c082823a2d5035c0960168b8e20080d63f5687b44d8ceda1ddef695f61af02aa3e60cf80f207da1ad968c36a968686b01a810a8678466a1aa16e04d65a32f5880e0168b8e9ef90c2322a5a11e8c0621e8687322e806226581a9a1bc0a608c80e9a1ac45ea0165a70d48bd6027a5a5a19e55a20ca08203e45030608501003cdae00367b39ec9169434cbd698b41ab43481a9a18ccc232f8ae23b69fdd069c996018818237a81a5461e35e461685f81989b9896c65a896685b115a6d5a15c06a03b66478fca645a14e29a282643b5db810a90f48e323895f9784ced290e4e4b2b581c292449bf2b88e4a07589be78488c23cb61f32b1a1f12b3ce422b3684f3398f558a0cfa68a0684b293860a093647b07ba4799e8cf721a2a56d81ac1d681a6257291a255270caaa24589c19e5de321d69e899e4df5a09456b31a88ce63b48f55214ca4621455a3568869e1a895bd568d5a21ad96b19d6d40e5058f5e3da941241f94099c1c2f20ba85b19b8c4263d0968d857cb828574b2b2ca831d912c9f22768a02279a44a2098c359b1de7e77d84127175cd79b19cd60da9be19b1c2f60e09be198bc31a9678c0996fc9fe276860a3ae5d7f0e0880e75f64e37ee9e8a1059e05844d4923d8949d06cc1ea06ca11192dc1f28c464033e398e63ab877231ca401926c796223645707b82a94bbe6e24fd84c652540d74368fea03552eb09892ee4baa0218fcc1f2472637f046826205b5a9f6a787b98cdc33e08c90358bacb369c162e30ba82ee125616707aa16558ed63a5908cda597563b3398cd658e48ef0a888ed86ccf9e8e960df30d8e628375feb86c9fea7e28d2e7e361b37e49fa23559fad65de1b2917997678c61b37449d620f19cf1277c1f6180a1b286289de8df569b5a6a1a1875df4275b834a78160f78ee81ea14759f714da1a153cc1be15b854953bc01e14754eb0de836273354e777c834a75654d7281a3b9530cca68b8548f08d806e976546f1018ced515c1ee63f53d743ea0b27fe93a32728f4549fc5fa39885b92b0cac29b151073fe876141ec6c6141864617a9ff61108761061c186441948e181927e1b18506398a05a67d81f64f5907a4e854331b1a11d49fd1065238606061946e539945683d93a249fa1d64a0c6ce1da527f061826e51b94e6515a0f64e88a22441948e53c8e564a0927e3d68fa23e394ea53b8ec62aba2ea50c86ae47b82c2243893224993d653094d61b382ae92f8866073a4e18bad45683d93a2441948e181818651b94e64a0927e1b287620b093d69dca49a8d7844a073a5bd83dc186441948e83da22b293860606fa18a47087727bd806a1b2a3828f584e183de0f6441948e1818e8206fa08a15660f7441948e06199464f58a4e181946e53994f283d94ee3b18aae3d8a1aa47d91da8ee8a066ca8eb63e88e0253a8f02320a6e653060f73e3a2295a6c26e3e38ede5db969a84e607b1b6a455061c186539946f4419aba523540747d90a681e418706194f1470c6021da5193073a3f1061d106523928249f81863d88f6a53b94ea1819191061d1c253a946e83d945688c920203f91f6476910652394064f582c24e8860206f9ef68ba818653062eb51b9106523a4ee283a62e53b8662673540751b8186530a4ee288a69e4e841870619b1253b51c3441948e181910652391c250c84d63e88771470d46e83d945688c91fa420869a47093a2078917e50160f7441948e83d81f6441948e17a946e85e81be862a1b24f59ef629286a68cd91c21b4943183de0f64e861d70b093d583dc2c285e93d541ed10641e948d470d106523a18a01a81be180a0f653b946e4a0927e293a3ba47080a64f5a35a097a4b653060f7441948e0fc860e3e3a0f69e4876983dc1869e8607b3b386628965a773b1a2e9270cce621789c295959c3293a1d5441d10653982ca9d693a1441da763d6910667093d569de0f681e91064f59a7628f82be86c93a1845caca811607b51b91064f582be9b793a17c1e2b22dc5a734699f05441d10651b9a726299455816ce6281e5a7328fa05a41f94ee19994f21a0907e53b8f668d5920642fa1164e885ce69c6117441a6de51b5107441a0f741f94ed816d4ea3e7a39552ac0c20ce510753c8f6669d820619e8a3e6d38f9e53aa05a47d91fe476910663b94c22b2a0422c49a0e255813a243894250c94aa5358cd683d605b3b48f4e8f08cd250ca7ea5355a77816945619b94f28d5920642fa1164e885ce2b2a04669d94e9845d45619b94f28d591fe46991f6476a05a8e98a423e7890e53a98ee53089425358cd29af605b81694e62ab945619b8ece184870284582ca4e881ee8a281be092a0422838a4a52a86ee05994f2535891e8b7605b53982ca18293a1290ca42816675b2c0a1169a7c1ee8eec1be844c60a84448e3238913d852c2067f9495f3b7826ea134187061948e25793a2) (ReplayFast.packedGroup 6 0x90e92a5451c676494926e237929a1e692b23e8927a2458b021e192263b097424a9974e3d88ec65a4818657e923a994913d1e6d2621e686764948afe23893524a948df49e926e23792a64ac8b6f2aa885e3b199e9237d27a49b89162c0878695881864ac88de2db8f8e4984b6f2d98b6e2d08b022d78b525a5891657e8cd269c914548bd2c64b4922e4a992c63b0922548bd2c648b92d31e6926148bd2c648992d62c0927a4ac922e4919742499c6c607da05948bcf622ab878686a920203f82c2953921a49992d25d3922e57e81854b1d2d61e3898664392a6238c04200d92c62ab927a0108036483921a4988a221b392b292a8f6204e8172238922e4a68b0a66e913d3d1ccd23958f454b5c67649452d3256973d4b3cc0288749c32708f723df9379270c9c24cf52cb2659cb54b1d456a3981714b0de8679183d674152bf79e9e3a0f59cf94adcae2869522f2499299483c2ca486517f632818543ede8a7ba83c67ed4e5319ca2592bad5ea151989d237d27a2d78b662db8b522d08d2a5a58cd2344896e7f546774ac86764988e522ba922648e88de238cfa281e48df3948aea43e9226414a77204e88de49e8b5e2d98b6e2d48b424a696962498cd2238917b26d818543ec8de4a34e532ba8e524894aeb2378aea5d04e5385e8aea486927a49181e239596b247e908245f922d2bace5218386120118b662ba855e14780262d081be15c85493b3c33e1284e5319d92612bad2460098b425aa85724f44abf3e8860e2938e62841a19aa33a151270cf624d048df19d87776ae926119dc6761dd907e4a946774c0921a1dd86762bd96aa49146771dd8af65aa8e522708702184927a2d78b522afa3a63e786f2344a2fa19d865e23792b12afcece0978aea2178aba2af897a7bc8af247d91d657098ee8e98f9e4dd4abf19787862afa3a63e7974e2ae9362a3a93592afcf5a0618abe87e47771dd928d394c7764c086129a792d22bf89862b2826241f9885393c5ca133874d270c7764bd907e1dd92f64c092b686c804600980360108af65aa92e219b86124bf865e4be870249e8b5e2d4930634486f2237ccd27da47771dd879b0b192251ddd34e4c0861249e8b5e2d987763bb8ece2ab8eea9a792de19e82628f68ad62b792ce4b28a12245885e270a5428b791ee4af913e4b089ca1ba90fa23747774d38afe4c087764de92da5aa932e88c920203f927a1e689264d195011e6c78657e974e4d747774d3930249e87861dda5629a7920e4b792ce3b4867a2848aa6a4695fa8b791ee44f92c23948e4e82c9b12a428f4e9598a464b58cde4af92c63e186ea7f187961e692ca2cc8cae45e8c967f2691b49e89264d192d54d3cf724ac534749e891e24393465cf934d8bed26e4db92994c0d302853c2be489536f28f8f9e85353032d986122d793023bb8eea8f68acaa4653031848b5e2d982bea4793023baa3da2b2936d237c8de081a2f9a47d07ea46c2ca4a36387078a38688c690b3b48cd23d364231e1878e2b788c94dbc2ca4db640309b86f16c4ce622bf82067c25733315a57933dca7a5cc4cf35dd86725f24b2733c8b2633d5a9f1158fd15cdce0e45257232df880e1e8523322b9a9d471c08615c50531b586da50686da1b3941e1b6944219a91c6a428f628d591f6476a90a47190521b69b1250e51c790890521b6943a1b694421b6a90a50f8f6a1b386d61b691c65cda4025c851c7243893224d923a48c942a5098f8e18198e638d8ada29191c62f857373daa91a88c9736900d5fa1818e3645191a6900691b47f91a6a45c60638da401a42dabaa4269133e3a901a43c53e3aa5053a438faa4148aca8e589e2a2860eb042a0ea931690fa42a90e1b69dde50f690f3e886ce1b586da506944250793ea3d8a69e4e185d218186627d062c78b187869585ddf3e88606777690b1b694358b1ca328b1651b14fa51a15c43078868305a2fc602a2f4fb30b68bda3ec69076ba835a73369031818771728e90272882226b2690308682166e168ff2498cd2238656f1aba56da3ec1661bb68f71b4a78d7b0c34a7b062db99ea2d9a3ccaa2227a2d58ddc5f68dd68ef20e8eb5a3ac91a3208ec69fd8cd24f591d5a39c1ee6a6638f320885e33493d68e368e3059a261a37c466118a771a36c44a9f168d73988a09a34c83a25d642f2b6a42da33c1f614d85bda32c1be7bd619b07d8252866a63da31ce5e3078eb98f8c6d298f63b73978e5a378a3b6377615f078917d46dced646d9ca5777ce368f887716e6c05a8575ab36e69b3e1089ab176fddde0dd9dbda30d4ea6c668bf06fa285a2eddc2710841278c68b7121a5b9a2ccd828ca68af165a5b98b1e56238c8ad293fa2c5a2ae1a292586fd5a4c4d65a468a7253a379a28c262907e41ea27c07a0a3689b2e88d8232e4143104809e05e814240fcff640f68972e087fe34f879e9cb8c05a24cc4a363a2b50a8cc4a3638cbd046c2a2046a7839e0817520ac8ae20a4bab2eaa31d415c10610888d6415839d)) (q (ReplayFast.packedGroup 6 0x2a289e633382ae0a484f6185870681388fa05d470718582ae333831e66480026548a8a27998ce24287ba66b8bea98f988a0de87051eec9e62a28cce24298ce18582ae0c799920df87071cb9131185c4f60ab829200099521d6999a0a6861663344f70ab8cce0c7800265485c62a289e627b89d267287063d0999a13d8b2a834933e633890a62282520de822254942af333800265485c62a289e627a89d21ee890a8348eba00099522798a8a33387ba242a0d266b837e23e82ae0c78a925cba04e84295bd1eec2ae0c787061ee988a0de96fe5a38ce233697122c88dc266b47bb0ab87060c7800265480aa98f8bea66b837e5bf968e336971237299a6235a4c663347070c7800265485c627a89d21c1a63e2fa8eb91c1d88a0de94150abc2ae333831e2a289e613d99ca1c1a04e23e47070ab84f6672831e664870666b837e1ee872e59b4b232e18b211eec70666b8ce61ee4b2362280569ff902a44e8c091eec37e50047070c780026548bea370a63e622837a59e966513dc31e6648002654873213d87062faa63e622837a59b8ce65af47073d68b2913dcf5a333800265485c62a289e627a89d21c142af333800265485c62a289e627a89d20ab999a1d684f61c1c90a8348eb913dc31e00099522a489ee13d82aa842972d13dc2ae66689d229b875a88899ca0c7999217184f6339963a58d8b066698dba78844f72748a6e1d6a22267289ea50d8b063da99a65758dc63ae42af333831e6648a922a389ee19a8f4219499ca0ab84f61a887065738cd25758db6788470700099522a289e62428617042a85913dccce2a289e65718ce633595fe5818dca23e431f00099522a48a8e2a289e627b845a115845224298ce66682ba194831e0a695fe13d96090c7c0026548452115999a633829a00099522628a922a38452194898e664999a185998614783260c789ee11582ba2798a8a116890a66f870659086623d0963e3e399c91c1c9ee00099521158a9211482ba633845a66f88d666984f656f837e0de99ae62285df20ea18d13dc002654845a66f845663388d6669831e13589ee2a484520ae85c633495ba0df837a66ba826622431f6648002654845266687062a489ee11582ba63389e62a2845a24299be0a695a6583961e0df8f4233499ae6728dc258542e30a6937d000c9820c782e24098fe613d99a201985de15999860bc80027b0988a02687b9000c34a0b884f66688066633a0ae66f8002177855e6648b22304c3d665f4b2327b8b226728b2a365a7592cac5c627a89d23ae4b23118875a8a447bb0d2a5cd177d9920b89022427834a1cb85dd13dd02a44e90263f9834a26080821ee99a613d99ae956a81e62287ee015809a08880dd1eec082260882a22b99ae1ee8bd61fb8c1113dc9821aa99b62f58d5630242e326082e2260831d000c982000831f2e78b9266886aa66d4003000903240689820b8e7fa01999a21aa800b7889991000d99a15a834a260800a3859016000a28e0c799ae2c8a7fa0198056668a55a62240030d28982000809a9fea7fe6228b9e66ba55a668400b664999a15a89ea17189ee0c285c20d28a922a3898a2638652147998618584f60b8800a2ca5ec301a8986263810a9bd5e3b78899320f49901788c3e20f299b5771c9d29625dbf0d39d1d442c8824425d1f2f6a5e69c68ced736cb362ce8d1571bc9829435b4b00d804205a5a77528893252b5a7339886f918dc63a18d510b3f58802433910a24e4e673999b4967ad43612f94f566ee73e50f590f414a289627cdae3305887368a48561bca06a0657af182a1615e1c05a9ef573f2e7a7d52e5cf868b141a72e581a53f5cb8e3f548e73db88e51e9cb9e1e94f8b3e2a1f15acc486a2b5687312a8991e8cb961e84d2311e8d214d1c78e4d155eb5eb867504ac12a99c545704a986d3f4c46e3f48b4a95e537b8b8a7314d8c3e25a1535f3e8a3dd4d6cf7a9af535326198854d3cab28a853479d586754d0c68e5e147a701987a54cfcbea8f8a6354cbce5e2faa57d146cee214653072b78ad6401530302aa88d4bfc6ee41486fd28bc0821aa88c228ba3a1122c48a96052fb750836a73252e37c685767d14e132e58e114b7d2e24b7a7760d5836674752e34b89dbe0db837e77152e37329cc60e29cd94b7c3460d49ec14b6c91653752d793d93a54b4e4de4e952c729280e6091527b49e9e221029c3149ec4061009c6d494d4165028f62504509311fa5b5176d0921764b1b3de868a69d4b0b27f88512b1c60e293a33d26ccac62c649af36d8dba2c7479b26b854626c47778a9a54119dc6761dd922519dcb0a2b28676498a2822c2467719d92522c2a6de0af92191ddc79a4a3877641f8a3e6c4927a49192a64ac92c684592994b1d5c247f91a63de8cd22b28b12243a6bd1ddc7762c2c79a4a349c72458aaa27189ca2c2a3427fe522f44f95f91e6d22e1e651473e19935238ca4621048df291884d1e6c67649488de4a6879a3e891461b386764948026238a4aa) (ReplayFast.packedGroup 6 0x3ad58675fa98655e6c3ae65d56eb5d6979a0c396e98fdc8fe19d52e34b89de15a7c5ce175969d8f8cc1e377450b17c85098f7ce0e32e60ab82a854d8f3c7427cb63a384fa5b18d8ce6228f8f9e3ac55d31a2868e574634b1a0868e57b62031a0867a5e2612f1a28682506600f7e29d5a0d49df13cacf862a78ed60aa8f2a461c9e22818ea91bac68a19e973916ed4aa16f450b1ba85ba170850a0c99185252e00e25260ab880854952aca0a40d94a9393cf923935f331baa83161ec396191587761e987561fce621b781f617fa0a961dd87e3df8f6661d47177dc87167d0401b0ec801a15c5c4f710a12e78c40d76e19f3e7cc9f360359c4d8d0c89e22c8aa18c6cbd2a25554f8c6954d8cfd20e4a3631b172953d8c5c37a74444cf13394094b3c9224b363138e7815e01262fb628a3c18b8c7da3494f4b3d28d7961acc9232298698b7ce5695b62c78aa896d8a9ca962a6864d8a8ca722a58f31192c25e3b486a6192527f1b4927d2afcfa22af629317f8e629df4abf1838a4ea318abd8a3cc9ea0e4d1b2eb8d19896d8927f5596b242867554cc5ea3e38e368789531640e13e282553317a8f8e398a23665a8e366398eae1708a46a0da169144c1f617f85110e8c6de17c81fe640a4760e8a1212c2c95a2c2552f54c952d4f5c3526c5479b2018799297e316297a3191e4ccd23b18aba320885e4f590ea47587914b3ca2603392cd894c2e60ba914e48a621f8949ae9883c35277661fb6ef9d6e0e09fa987cd15a3cb580b5fa98097fed6d23d896c54c7d31e3dc9315746dc8e0d1834e8584a7b29e86554afd2be74683ca7fe5d1b7469d59336c35e1008cfa33661b3015a19b0268bd692361636d983ca6ce5c9372583be72460c37a1840a70e60a33b78655816ced61475d1b4af83c27465ffb79e83be7b55fd794e9fd69909ee97f5e4420f09d297c8c78a1e388fa19d52b733d8f2e4ad877173ad9767c89cea0f083de7405ceb74883d273a5f2365da45e0f89f217f1c1127f8a7aa3cd4c233428c223774c1330488417c6c6069025ef3044a82d788e5569048f35743c0662e7a0ad38ace2a74c9e560ef9eb938ace2a78b83d673b4e2b0f283c27434ad32b48ed638a8f31731dcc273183c27335c8f7239db20ef9dc1723c3d60f29da9415cc4641550af3ed90ad6b3cd0e19d8419671d9c694f95d21a896556b1ce369095a031009db1672c33e02aa345671e53e58059bf8d7a02966de13e3ac59af24ba499669d9a6085821a6cf59a76b1822272341270eaa7c604982a9668cc4a360a0c1666c38675159933079159662c24a07a9b31206e3222064277028817605c827688ba80d176c56a176598740da63d65fc54a6cc828e00b9acd59ac15280650a32d390a1568d40e24c93fd54ed5a259a553354c879654e595318080f9640c5060c985b137fc51637f4f5728f8b11192c8fa23f8cce04e864a3d54b0b8f58c322c258f31a0a2dd633cae2802588b08186ea8d857db098a29a8c49a915edd15a5e1e23e82e56ff25491a95afda025af82ca0af93d95afd4920b093c559ec11e05c566723d8969590c0d240ba61158fcb369a5563b5f6982e3dc98350a9c0b20a956372918845587e3ce2c456176ee9bbe3bc9bb1583df727c986227a2560b2f58b8698b55bf56f9b192e9c9e22e9a1e1581c01e03c55ff2de8c3e302a69a33a55d70278bd6100a62d2e9cba63ae55bf56f9df513ec4fa78155cf104842277f55c76d9836a7b655bf0e09ccd56ed7b619d55671b9a36154dc4769f1424f17b824d549cdd63eb550f11ba7c5261c2ee2628986315a20d4cfc35e33651333128bb23c78cb9427c8f6366a0a1405c596120972d0d0cbee1218341379e72e3034ce327b89d20944003000990215b99c63388002640808627a89d214e85722eb8eb5338c0026408ce282299ad338d8f2000990281999a22658ce227b89d209189e62748ce22ff884e62299a220389820859565338cce2000990227a89d2980a6a6346cbc23ad4ce3000990214f99c614e98f2980a0662ee852266899b666499863bf81a5336cbd69de4c1301da7212cacb860d48bd6303431f2a4a349002c40654d4003000831e00284ed1c1d032185d01a9ff400b00287060c78a6e2748dca2c4400b00287060008616380831e2a38a6e5438f39002c31e000870699f80091c1c7066644b230d3a0ad2c3c80e5e147070008616380831e2a38a6e2749e223cc87061798b0e1eec8b633047072a38a6e3cc99ca1ce89ea274959636b8ea9000c0021819989185d9c6000998a2a48a6e86945e729b89d236da3f50c7d97e0f59991000d9920008c110abcbee379400300099520ba898a26182ae66f8bee4c0988a015837a0c787020028c4a2dc8b760bf90224278222179431f664872e00099520ab99be2fb82ea171898a26189ea274831e3128b722e88bb23ad431f0c7800265482ae66f9302622837a1858d9e13a461766d99922a38a6e6728f363be96cd13dcd8e3128d190abc31e))) (q (q (ReplayFast.packedGroup 6 0x99041df265a821053c1de098814e8e58aca278a41d053c1de13e9a0e13e81de09884ea6979a6628e9eea0b384825809f721ba814e059815a11d86767a2873e53194724a1945a53f93a65368ed288c8e56078885e47d91fa4209a9216094fa1898aba44a46eb12096020fc9c6a51c945a53f93a688c81e217391fa420858623b93a651685ce1ba9f41120e07a52442cf07784fa0988292084a28a8d39bc6120814e059815a123847678186767ee9e8a0b68bda3118a5e4a294c64a1945a53f81860b38ab26db90129248ae253e8e0a3c24a5f07784fa0fc990e5244a3b1358a3a1179f72580949128ec4d60fc9c6a8d39492580954e7dc9f421149e061ba88ef4e980fa4bc9bbd1bacd2a1fb8c327eaa44275ba06614f853a1489f867ef9cba7c98dea38444fb13a81de13e8a5e7ba88ee28e86ea7dc9eca165943678184060fda5a5297c1de13a84fa50d8a3a1ba9f7251c94fe29793a64d98ed27dc84a650285d67d0874e16590ba781a0b21058f4d297da6269a903d28ec4fa85e949128ac06a97648ef8c084fb2978a3a7ba876e41484fa7a28a2a81490923749fba83688ed28adc6a28aa04128eca5e28ea7c65cb9e8a781a54250d4a3b6989a6a71aa0429dc89e2414a5f278184124d94a2b080840a1009fba0d09e0525ad45a5cb911650248f75d697521e5976523bc40678144eb0779a6209888f68e5a78a2b289e228a8a3a7f982aa8da9f8625a966605988ee7ee8e4e7a28ec259184e9593c1fe01256470ff942a06187965094ec385e90525cba4e1393cc669f248f73b081de53d8e4e9fa88f652499ea13ac4ea7ba562b58a94c5393c8f652482622978166393562b24b9a75580e20258097c9393c2b219a947253f945a3939409580c66e5e94a5f1bb9f721ba869229797454d9d9567a248f723d8ec353d896e7e6a06e53148f7098a47223d9f9a53d94c653f892e4a394724a1943669da3c247d91da1818c2e67394f923dc97623d93664da860630ba64123dc26291ca17a53f88f67dc8a5e3b048f723d90513b0d73a1a697251a4d7ca5e986925dd48f73359fba23d9c6a0aa82020d09e0610484027a2a5027ba421b0d39e05077c1de0868ec1546d38604f939d3b0e1163b092f76989a6a40f96bd3b0d8623b0961140fca4e398a1c2841a00230ca6452afc1be5af421b07792f60869aba6719f721bfa42a2af903d086c21a4bdc4d6a40421b6ae99c67dc86fe17ea42a2af877208695194bcd4ae033940940fe58e03e9bbe4e980ce52b421b1d48219077d86a5ec81de41f96bd3b0c6f29839f71089d03e05241df61a907e077421b7d0822290941df5ec986a53da506077a8f608694fe3b094c6516a23247f91a64a1860630b9b62a45421b580964e58a965657b92f24bda23247f91a61818c2ea45892e58941df6719f721bfa76e17e9f421dc943608694fe94194f63b48cd68f0825e7ee91f648090a6403862a4e981de088829e6ef84124c09e05086d51a580964e58a9656591821a089a3c247d8c1a9139a0a3809626291a15113ec3f60fe83fe13e57b361aa1f699c986a29393da5ec9f7288d86f199cd86a6989a6a2b8a1928628a9e01aa2d525ae05e25a9f99995c67a4f066532ae8f0d61ae642610d8423309fb5610e4fa2c5a36a7e1a652532986a1e58c926106653321827d990ccc26129fb561cdf4275ba1d60de93026ef584b6129872322984d98bcb3e2d68cb94e8cc663ba50ff2178cd22468aee44a90fe47d93a223665b78028f3a9ea9ce98a9c86a818a82e8a948a32ed88a296d6277112a275612cc8632498496a5c35a73958231d69a95563d8a28d5557b1aba35555dd57a5638c9255d557b3218c8a55e57f35fc8c8632297f55fcd82232497f196dce0e32f65b34fd80ce52065a77a290927ee4a5f1a886ae5e24a272488a263958a5d1e4c91a1e44a5f33487ce29744bb12e843d962c7561d69eb9574c8127b546871a195d259544fb7ee84fa71a65836d99ed62009ed1559c27a559656f12b93e9953c31a9c68ce9950c39a5e2830e5ab653f50d84b65024fb33ec9041507c68a19e941d94ecb9e0bf62438a388c912fc4be239868a890645f12f88e6335a6913d2ccd63d25233020923190ecaba91754f318094f151bcbda51b4e130188e11648df22648451339885116b1cf866b1510b016910961dcd3e90e586f27b986d565d876565650f0daa7c137fcee237f513336191312e9ca062e94fd70168fd520ac08220a61af01aa1ad937cda2a0a649b219a83d923e7124646477017a7b1917cf66a3a61670daa88533cc9fa85948ef2be88ed1bac6ea33c41430418141910cb8696951b746d8f2d90ec4229955d7f3e1a7a5046ca9a0465cd70329cd565ac81275f441b80b841a9b05867235842a747424f07d824d39acafa39aa7295a7c78a1e399692b3cace8c789b9553d69e55358631bc95e27dc57eb61997ea3d99861909c0fa6ef5f0780b9f058acce5e84fa02e8ac49c733989c69e8640b39885f2) (ReplayFast.packedGroup 6 0x6ac71a7e69bbe06a9a6269a8dae2e8989e003a8622b88e0e0a19cba0858b0219f81364b58082292997a211471b6ef9d6e01581aa1298c722c09a6269a890e36e8aea25d896e330963e1fb87d61c68ae27a288967ea8b8623b8cce6218c4a0a89c6a93f9f862138a0e34583f21169e06a208b0e35ea53293b48ef6ef80561fb87d669a9a621c68cc22b888967ea88ee2eca4fe7ef8f327e18a968aa810a04d807a72e8b9a8ea972123bccc22b89a6269aa86232f8136383807a020826292992c696448976989a6a2e8a8b20039fba38388720a1a0d272e9e069388216026a61240b80dd06ae50a06a44fb0168b82566a48a97b41ab6ef9eea75b83720159a6269a81aa7e684fa7ea8d6e2048b868669e060ba8896212878602086aa2ed8a2e2b587da1f7a0223838b722b48cc5225dfaa7ba9bbe7e69d6e0dc85bb20493f913ecba27f5a3c60448c56225807a8688cc506adbbe7ba9d6e0dc80562c081aa7ea8b8613e87ee0bf8b860dc8056409902a3f9913a566a5ee71a88ee7ee44fb75b8b866ef9eea0dc805625d8d8a7ee85ba9f8a5ee45991723ee8fe65669fd671a97320029e0506acba236a84f9004c01201a8a3a15b81368199fbea04a80e7e187ee08481be72e89961e8806206a4a3b28e9d6d3afc5ee98a482301a9a6269a893a7ea837e0d48821169c5a62824a3b7ed806a8f1a84124ecdc6a3448237819f4202a8807a1b80f22088836a2245072fb84723af41837ed9eea0f69d6d004c14e6ef893a01f904e8229faa141836a0e4856e81985727819f427ef9f862cd8ffa148853a1de805a6a79e8a7c99cba71a82de04181825c8809600445076ef8b027ed85061fba08a7ea8b7a01fa3c604d9e8a0429c6a2019e06a2084129689f8628e8d567e64a3b2f1807e4c1813609a915e0a3480701f813600aa3c67eda08a7ea8b7a6989a6a15ba06615c9fbe3cb9f862cd8b3a2cf833e0ce8452116a1227ee8eea297a2d645a828a43287a272e45072019f868229faa2de807e8f181367a2810a3109c6a0258a3a1419f9928ec9762598d2a3688a3a2339fba4598bd2108a879413c93a01fa3c643e4fd72b8976e7f1450720185067e1805a95a8fd540fd2da5324fdb026904e0024f0b002a71a51b493b7ed814e75b893a0f69ee924edd6e6ef9fb66989a6a0f39e8a044893a87e834e0de9e067d08bea110a6ae54882560cd8e13164a1b924edfb675b83ce7a281126579fba2e49bbe2c08e121fb893a7e6a3c601e808272e9f863c29faa91d8a5d3c2e3c60209f861fb81126579fba371896e23384e230f83f2112844271a9e0676fa5e65cf903124ec7ee0f39e8a044995e7ee80566989a6a2438f0a71aa03e02588d60368fda3fa8fba443a5e624e9e0632484425be8ae20954f0b044995e6fc844a31aa37a83a4e137ed8b922c08e127e6a3c625d807a0209cba7e1a47628e4ec3406a71d384ce127e18e4f020a3c5384c5067ed88825b54aeb75b9bbe6989a6a87e834e0de8dc67819f4225b89762fa8ea661b87d62acce7e2824a5f34ba5e928ecd2a3718da27ea9fba203a5e925acbba98048ef362a4851c6ccc28bba50295592e622546871ff879d19fc67e24c94b119fd4ca24d94a116ecbb68c7450720488027ea8baa7e144fb32f8c567f544eb6ef9d6e87e834e2e8a16a78142cf39fa815053c2ce05384fa14185ba13aa50a7f5826e2b2a89e68844eb7ed9eea13a90f916ec5ba36ea78916ee3a62b2a19603e9bbe7ed976e16e867e781845211086467a2868681995f27e18aea7efa82226586eb14b9cb91a1c3ce75b467f0d3836a75b86278229fa916edbbe16e9e8a0f39d6e822a0667eaa7e25b88c925b545bb0fc8d2a110844a1139e0671a9fba30fa5e67479032235901a7e68dc67eaa5a27e1a0669c79d6d141c2ce2b2850616098929429fd5160da6269a90fa0448255141daba13644fb6989a6a8bb984113ac3da75b807e68842cf13a814e62982ce13a814e13ea07a52486e67dc94fe1a0945913ec2ce13a814e13e86ce4a0a4ba651a77223ba1d2149a46629ca4d683a810a657a8a513ed49294f84da7ba44eb05382ce09b9a6a13a84fa5af85061b7a71217f8a4e87096aaa318c2a6e0450713e96be516949250285ca1829f4113ada6269a84fa5af84ea1be81f669c85fe293850616e44fba40826e6989a6a16084d65af86261a19f729c484fa07d851239885fe293a1c25aa867d1a1c3f234a86121178462111845271a9fba7a29e060418c462f6839e41690b633b88d65319f9a36e9fb65db8c9253e467f194a21630aa02d189c582135961259595b618986de7dc96be1c685ee7d04627129826e57ba34a1729f727d0874e11190ba82c95c2594a13a14aa0a1160c5824bd85821be84e9160d43250d93da160896a71a45836989a6a0a69f72502945a1d4830e7d09e06174a5f229393a50b3c2ce05344cf53d84ce52444fb19f979113adf7213a86869c9981d13ac686584448358a94f50b3da6269aa2ee)) (q (ReplayFast.packedGroup 6 0x7e6a50e45a90ca6e688211e9c2da7a2887e22b9f862c384129379c691c6c0ca1168bee0cea0660249f869f89b9a016a5691a1c14e0369fb68229d6e189e8420b6c44e94a41833799b99053c14e942814e7ee801275b81827ea82da78188b623085827e69f864358d3e1ff91722ca45832e1887e22d88c27e69f8601986850b6dfba0609faa2f49d6e2e1814e036801221f82da7a288b62309f9a7e18d3e01987fe1e790c6435913645c98763039c6a189a1f90b6c2da053418375b814e7ee80da004887e36b8ba21609e06060a4e222d88c27e69f861c19bbe912a15a0b584e2875a86a71a88d650047072e780660d3809a200a7ba97145832e88dae7ee887e6989a6a8348bea85a9c6a1fba16e19d85827a2842204188b62309f9a7e188d60198b9e1e790c63fb81466efa44a98da3e607da0dd051c09605145832fa82ea2e88dae3158e1a110914a67fa6aa45685190b6c0da11098910b5c4e213ba86a1d484a1060c0da0538dae0049a6269a8c56452895e7f8414f7ee80da004887e7ed8c3e05381827a282de0f39d6e01fa08a15ba6027ea9fbe8198b362dd8bd27e1877a0b582da15e9e050b5dfb67ee9faa0b69e0693882d6024809e03c9c6a85ba86a93142db02aa3e6870833d060dfb630f887e060a6a69808ffa8199faa2ce8b762f09e067e18bd26fc9fbe0b6877a71a809e10a82d615ec3667d0853a148858272e42d734b90d1060dfb630f9a6269a9d6e2e481122b78256112844271a9e060609faa34b83521c1871a7e1418375b8ade0449a6269a82561109e062f6844a71a809e1119f720fc8b9230f887e6979a6623b82fa87581827e68d362358cee463918a3ed90ce4548322325857a15f85760b59f863a4a8650b5c2d61de87a61e7912e2858e061fc8eca37b48ef2e48c3e1c69f861c188ae34d9f991c6c06682b414f7ee9fb630f801221f9bbe1c688ee7a282de8229faa2de8bd28199f869f8814e016a3b20e4856e7d09fbe1488dea7c948ef6ef9fb630f80da004887e3fe9e068229faa2de8d2e0da814e1c1da6269a87051c6dbbe7ee9fb630f80da004887e6989a6a75b8b920f39e8a1c69e060d388ee7ea8d2e053870722b87067e6986671a48ef7ee834e7ed83ce7a280562e488ee82b9c6923bc2ee03680126989a6a1129bf25158b4a2d68b5e1c184e23718ade890470711281121c1471b7ed9d6e0f39e8a0448b926ef9fba036801221f9a6269a84421c69faa87e8706053dbbe0539f851c6dfb60f39e8a04480da11083b22d78b4a2ce82ee7ee80126989a6a834a6aa71a8fc60ce820a030a0de3719f9a4429f861c1c8be095462711580a2931a16e86745837c988ba37aa3fd060c83a654a689036c0da9428181036c0da1609f9a0609eea0049d6e1899faa35b9fd6332955a23098927819c6a7e183f21ffa441189c1820368c4a16080122f78d827f5968655688aa2319fe20bb8ede3448f3223f878a45640db1609f9a06080da0049f2225a9fba7ba887e6989a6a75b9fd62309f860198b9e0a09faa0dd87fe1e7a72e97b428323188aa7f8863631582ee624811201a88c22e8862612780a20a0a09e81c8ede3b88be6452a49aa0146272e882ee62480aa98d981a01a9fe20a09379160c26a060c7067e69fb61899faa2de9eea356818203685821c69e060d78bd643e955a71a933e410913a30387fe208e0667e1471b2fba63e11c90f9160c6261c18de27e69eea7ed9faa356818203680127ee8c3e43e81122089e060d784061c69c6a2b7858211d876e4bb48237c880720b980aa01285722cd81fe0cf4707189818203680127ed9faa2de9eea35688b21c190fa332955a7819c6a0d795d51c5cbc26b347077ed9faa2de9eea3568dd21c190fa160871618192ed1c5deea7819faa0d787165759c691c5deea11d87721c596c91c1c0727ba80aa03aa1864bb4627036a6a606045bb85ba80506ac0aa17740db06aa50a036426b22d801106adfb60369bbe7ba90fa09a9f9a06aa52a33283f2781a08a7ea90c2967a50d06adfba81981a909adbbe004887e22b9f8606a9fba94a8cca0fc9e062c3862506adf862e39bbe004887e8229faa0e3814f9f89b9a9cb8a5d036dbbe00481827ba9d6e0dc805621f88b62309f9a7e18b9e200879e7f590da3fa959a0369c6a02697327814013053801206a826a25a9d6d09ada6a69888ee06a806a04d87067ea8116042826a8f19e8a16e9f9a2088d8e330867e58f8ae28b2a031208cb867e69c6a00a9a6269a9fba34f88d61089ffe463916e208837e0d480f2a039f427818a4a08c8ebd208cbd230387eea04470736b8ba2a1845bb23b81aa01a81360429c6a045a3c67a28b026989a6a36e893a20885ba330896e7eaa4fe8aa9f864c080667818bd61c1817923be50a23b4a2f9109e0523bc1aa01aa3c67f5489736aa8d106ae50a06a471b2359d1d16ecdbaa18813506ac1aa7eaa1fa1c69f9a6ef9a6269a98be00f85ba21280822ed8a2e4c1a2d61f68c4e88f8cc5) (ReplayFast.packedGroup 6 0x2e48c3e67599da65d811209a84767709d162f68f4233a86be46347bf01a811237481aa14084761fd461701aa3c665d44d304487a611d8809102db6e03a430b00486260c287f200487be22b887e189814e65d811239187fa6469d626ba9d562e387a610284d206a8615134dc1e0fc8c3e7338bda134a5e5102d9760448e4664687a60fc9d6222c889e11d826a7459cce3d0840a2f695fe75747fb39188ae189997604483da6909bb27df80662e787a61fe850206a846a374880b7458f425c44503140a0ae13a47fb65d811239183da69088ae7df88b2227887e09a84ea1029f9e1e787ee867479f2e780661e7a72e2ca47f70288946256816e8a2a2f51efc14e1d0d9768f1806a1badaea0f69bb1185cdd2503440b20ea19d053c012053840a37686167449ede7b89ed634d99d6676997604486ea1d087a72b782551d0dede30f997611b874277046eb7b79ee27b58d3615f461710287a6004457f140a74299d440b1028012053889e22c9ee27449ede15f9c422e48056185a0ae7704617004814e22c840a18546c311a863654846177b899d66769976044825611a9d163d0941515fdede34c8c3e67599da65d811209a8616770440b004862605388b222788ae21f87f215f86c27589d567078c3e2e3840a1ba9cce2f6800a134d0324108fba45490b641a8c9633a8f6613446eb22c80126468e4665d8112095846a7458f421c9876e52746c300483da140840a1b09dfa1ba80091b0c8ae0f69f7e22c80122e7840a0f69a420158e4665d8112095846a7458726134906e1afd01e0bf46871db829a4f1457f1fc8e46189890e65d811215f991a758826a30f9cce185c742095457f1fc8e46189997604480560f69a426919a3e7df8b9e09a9dfa002868640c90ca1e787fa2028256002903a42c840604e811211d87427458c3a2188cde1c983b68ae861244086c21af81e615f89cd09ad50e95e87f609e8fc9053c01205387be7449ede7b89eda0158b921858bd22978b2e1fb880e09a9ee5185c61645a47bf374997604486261fc88ba7589d5e2de88ee707840a13e9d560208fd61d297f2134876e41ba82e45b8b3a29787ee1ef48ef7589d5e2dea3c60209d56203a5ee4598fba0028fd213a48bb65d83da22e9f9d13ec80e13e48bb2e183da8f1807a0209cb67df880e91da5ed1fdc46e9b5426b8099ed1053c01265d811209a8dda0538e461fd9ed67b799d67b88d3630f8fd66199c421d082562b2883f2c19849208c7ee2008baa7df47f7004826a1e9c6260c2cdda50342a73d9950509ac012053826a7449ede7b880562e487a67b79ee234c8c3e67599da20a9ed265d811203287428f195220958fd601e9f6e2b58aca725a4ba9b882165659ece30c82a6a12952d067c17e067426b0538012189826a0c247f37eb83da759426b189940e65da3c601e80160448d2a1a188ce30c82691e9e0ae71047432f683f211da61282d9d151c6c2ee80ba7a90c2c30a1c69c6249e9fae1baa5e51c6c3da759800a10186eb3ee906a1d284d11a1d9761a19fae00284063c2904230e90b60ec8b2611d8f4274546870f69d6630f8f0909ac9668dfa101053c01265d826a0539ede7b88d325bb8c923f5970d053c01218984ea09a99765bb814e3f59d62324970d13ac4ea73346273588d4a7eb4583901a23e846426b004997609a9d127589d667338fd2707840a160846a7458f4218945832faa6aa0ce95223f1967600b8c923f5931909ac0123918d2a65d84ea2fa8fd2140814e7b7858211a9d1609a986e1db82b60a6872a56946273f5971632496f1160d9d6044a6aa54885827ae82569ab8e11053c01265d8fd21408bea391814e61b862611a9d161c9876e0ad829a5694627044a0369aaa6ae54885921fd4583025805608880d23b08fdd053c09601583da7cf9fae1d0840a05384d1140dc420f69c6113addc20f69df909ac7667ae9ee27b38f421c796d1053d06e3f8a5cd036c2227ae4013140a50a05380da1408d8e0049a6269a9d6e09a987213a9bbe4c09e060d49faa2e8a44a46f857b20f8e7e28284f701aa86d13add6e3128d8e032834e87e84ea7818bde834a0168eb426b140814e036801213d9bbe09a857a7a293027819d6e22a862671a86867ea8bd6160a7b605e46873128d8e2e88bde91288fe3444627363846613844f775b850200484f6781826a7e6809a015887e2309f862e788029cd457b140814e036844e62444f7053850203680121168bee13d886609aa5760ce426b09a850305380da0049fb61a19faa2de887e0b69e8a0b78c421899d6e1ba856e8199fbe7e1877a1409bbe4c09e062f58579140e0667e1836a0e49b9a7819f4243196b214e85223859cba7c9960e14046eb1899d6e01f82da7a28c422de887e1c69bbe4c09e068198bd67e186ea13684e234a8da27e687fea1f9c6a988a43697646eb8199f8615b9fbe4c09e060b69e8a0fca86a1189c6a041817a40c8b8a432839e22e86ea583471b1899d6e21f871a78187a6))))) (q (q (ReplayFast.packedGroup 3 0x1efc06aa1ba80217780ae2ac46c31a186c21d0d97602a806a04482ee03a80f285b86761badb6e8d646c303287411afdd6220f9d591a1d976053826a13486ea0dc838674c830a7458e462fa986e3f484c270782b61a1450302a806a20144d31349aea0e39d5d134c3760dc9bad0c2c46a9ab426ba4183720d19b19053c012053830a7b79ee26d98d32185826a3769ed61349c429d088d65bd44d309a8dda1859ede7b88d3267599da134997509ac6167b79ee234c9d122e499d6676997604488ae22788b21e99ed201987be09a85021b09d163d0950509add1201983f27b78d32) (ReplayFast.packedGroup 2 0x15f806a044a19e11d85b91a1d9d667687bd189c30a1d08617185830b13a9b6600484ea65d9d12053834e77083827b6837a7ae830a60699da2fa986e71082b67b3876e0a6872a4f144eb05380121898e461a186c213aa5120d183567579d32758991a65d8fd61ef8dda5408ef23a49d69)) (q (ReplayFast.packedGroup 1 0xffc3c6795430b83083fe0fe9c65053c01265d814e13a9d120c286161899dc2944834a7b69eba1a19ed63769ede7b88d3267599da04487a6) (ReplayFast.packedGroup 0 0xb3cbea3a982cd))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,14317174956040),(2,20218437193225),(3,16317984118961),(4,67174460),(6,16111004898981),(15,104611),(19,114353),(53,1116400488646710821679128),(54,6486027157910025),(61,29161229444),(62,52506761),(63,220001),(70,8388199889581711),(73,12805221465750),(74,27702433451),(80,3591766269508623),(81,9505146761122825),(83,9023586211809340),(85,3735818307338051204),(88,16383072362119),(93,27694546063),(94,10351220562611727),(96,529875341137587553456137),(97,108628),(99,49099411),(103,18986311887364),(105,8536936703509),(106,31327604361),(108,78483),(116,55939717),(119,3826099819509983753),(127,93843),(130,6838365632402564),(134,4617535428350986761),(137,5316995106446513158),(144,24736245896),(147,14868009003144),(149,7826077120026250),(154,5851894030295593),(156,41756302),(157,14181759262345),(159,8881057728362565),(160,576570044045287481059399305),(167,10066995192540174),(168,16455824414897),(169,16510021328961),(170,21381065870),(171,16524814671015),(172,25543128206),(173,25543126158),(174,13078081645710),(179,8213242654846119),(181,4331842259737201801),(182,62743211),(184,10878094946319),(191,20079519484420),(193,32808988850),(194,8385581942858287),(196,10347922430381574),(197,10351222040580135),(198,10351220965264902),(199,108180),(200,10351222040579590),(204,24473325190),(205,30917876903),(206,30915776134),(207,30917873286),(208,16449638321798),(231,10492234943714826),(232,7190968631385762),(234,25010198154),(235,31455796395),(236,31452649098),(237,31455794826),(238,16105367754378),(250,10562741398691887),(255,6485621420879921),(258,3500503436877958276),(262,1145039672863143739874978),(271,2787442124183280833038),(288,8459669897003089),(290,62738063),(302,2787497856710645404174),(303,1182883608858062778415),(307,16522789568561),(308,8174062588158505),(311,14315832778760),(317,48574089),(318,2003297341852884489),(319,116901),(320,7825389793922697),(321,32274994855),(322,2272450765164900068484),(324,12599466743449),(326,32812922551),(327,16655125669522),(347,125605),(348,59853444),(350,4205180241432900233),(352,4620603913695495330),(353,5588936221332884502),(361,2051487104609281724054),(364,13081444705446),(365,13288005780628),(374,591432726140486961688),(375,31327588998),(377,16593262585521),(391,4257884227614307896),(397,4006951489216804523),(401,25550480554),(402,984165112332262958710294),(413,105667),(415,16520107311697),(420,4041782089664217151),(426,62236869),(431,610434161800020172967540772),(440,14250078461599),(442,3699788615755828356),(449,1025256141130255059465),(453,4422058846386473634),(454,8847113526531722),(477,605460784626970627185226),(484,2079100287518652014157),(486,7755433908474021),(487,2021312224493325861),(488,22280832846357),(489,7825389254170250),(491,8495405637407368),(493,16315023724741),(494,33885903569),(496,15696547383940),(497,25682597543),(506,8671741968469127),(517,1876493624525753364),(518,124174238938622361375354619674268168),(520,2180920340594936805385),(522,61186757),(530,15970888681608),(532,15970888682632),(533,52260007),(540,16386830994574),(541,7297136859622022),(542,16108059989642),(546,12428548212038212),(547,22829382801988),(549,8354737942796425),(552,2310174818837461568154),(566,11759150178276422),(567,15969948371080),(568,15970888682692),(569,13449173378826799),(573,2069861580118660516398),(574,16383207118022),(575,14321487285390),(576,16383207117966),(577,16383207115918),(578,16383071587470),(590,8213379964560009),(594,17622439400078),(597,59087561),(602,62212745),(609,16317849118379),(614,4088820295309897),(615,11969020535539732),(616,11970670340647444),(619,16593262588081),(620,34426176208),(621,213),(622,16796599290004),(623,67238613),(624,17343530992225),(625,2310318100881637935),(627,7588219999861902358),(631,25953922713),(649,1182883749597433589273),(650,39919241),(651,619755115091779163965114895),(656,59089049),(660,4620000817442748977),(664,16387099433670),(665,7444245549811274778),(666,6767927609032232),(670,17209580414122),(687,30115183765),(688,30255718093),(689,25945780872),(691,8600683877339284),(700,7444350964144305695),(706,8493548194590856),(707,3699591022661129),(708,30256771280),(709,67224265),(710,13449174318350895),(711,34418831568),(712,2003119356790968836),(713,12886153900104750),(716,7011619336587609122),(731,4477020381945421),(738,201515),(741,34020371106),(742,20081801185813),(745,34419863703),(746,31326310597),(760,1211263736290373909704866),(772,1121344577336142238944393),(773,24754071572520),(774,213845),(776,4620181354269991087),(779,9024612311068834),(791,8425243860378778),(816,33885903564),(818,62740135),(822,3947873821806095),(824,28368253576),(828,4511353542591983236),(829,34426181787),(830,10387094950403112),(838,16935783854245),(839,32275012782),(840,16449637537418),(879,4348835686387863600),(895,33081648827),(898,3728498226572526126114),(899,8354875116201114),(906,12668050688056),(913,31733932196),(914,55918233),(915,53578411),(916,11056285351697946),(921,4457805617201508002),(922,8142461599575702),(939,34423820472),(947,2199312553989791882374),(961,13378874294458428),(963,6849983777409644604),(964,4530145099213014178),(970,1197078190555085140475534),(971,34426185964),(975,104583),(977,6886012574027259447),(978,310085840762002314196705327),(979,13449243308645438),(980,13449243307596862),(981,59095248),(994,66437819),(996,22076165223991),(1004,5318266220830557223),(1006,199463),(1007,7154040715702963204),(1008,12806296000167),(1009,23398796933),(1011,7858231651104809),(1012,44912271),(1013,34426181803),(1014,2002134881976193540),(1021,207631),(1023,16524813650120),(1024,204565),(1025,15696548432516),(1026,215833),(1027,219935),(1028,207649),(1029,25684168335),(1030,201509),(1037,8142874722520726),(1039,8458432923353681),(1041,199467),(1042,4439367835568381575),(1044,25954172462),(1045,3911039375384070),(1047,213805),(1049,217903),(1052,17349582608037),(1053,25543126155),(1054,25953136303),(1055,129761),(1056,215863),(1059,196407),(1060,32126883471),(1061,24472538767),(1062,203577),(1063,17693038444175),(1064,32677945006),(1065,213819),(1066,2310248833389190687),(1067,163623),(1068,204607),(1071,222017),(1074,201541),(1076,2021313870263504390),(1077,207685),(1078,208709),(1081,219977),(1083,213837),(1084,217933),(1085,605636479972149027708493),(1086,9023440718200892),(1087,605636479794780565183002),(1089,6803665254698661),(1094,1071859813390835029012),(1095,1182847721010469317140),(1096,7444104811786046486),(1097,7732335187937758230),(1098,7516303143849202714),(1100,34558303981),(1101,199535),(1102,208745),(1105,66446011),(1106,17349582640361),(1107,8174891275718697),(1108,201581),(1109,34556706481),(1110,8918513877615778),(1112,29039080084),(1115,203625),(1117,6597816280586419758),(1118,84),(1119,64063572),(1121,34423820439),(1124,13357122403989),(1126,1016519721563463126084),(1129,217969),(1130,63292112),(1132,8706511870202564),(1133,17626207217392),(1134,17349583166180),(1135,32140284616),(1136,34410429593),(1137,59853461),(1138,4439367835568378503),(1139,16798747553975),(1140,13449174318341663),(1142,213885),(1143,13449243306257967),(1145,4402949244878872597),(1146,6903672856501586966),(1147,605636479971047367548990),(1148,8600956737515656),(1155,26212352577),(1163,28329629755984),(1164,28104034969),(1172,33881653800),(1177,25953136281),(1183,13287467605654),(1184,17618139181215),(1197,17626205094576),(1199,14317318129744),(1200,8385998045109290),(1201,13833189533829),(1202,4256613390003505724),(1203,11548249968366105),(1204,7895063665613336),(1207,8175442374248489),(1208,2180145022593368354871),(1209,16383070527115),(1210,6766068979761182),(1211,63012913),(1214,2143142813759340562441),(1215,13150432353326),(1216,32124522121),(1217,30659676804),(1223,15415074128424),(1224,114368),(1225,20434174495),(1226,17622161227813),(1227,17623238659737),(1232,6768205724679711),(1233,27968494750),(1234,8916931445363899),(1235,1948551218563944980),(1236,8881747069334682),(1238,12956454058762305),(1239,8494030173344449),(1240,8245949616123941),(1243,63292109),(1244,4295601049061874729),(1256,17351060321451),(1267,15420593617996),(1268,114340),(1269,1700095637231528856072),(1281,13484212781604378),(1287,12805209883199),(1291,32274497233),(1292,34410428087),(1300,31860293291),(1301,53304491),(1315,24869412489),(1322,4439367835574685334),(1328,34426184421),(1333,126617),(1337,3752846776486359593),(1338,5851883828957705),(1339,16655125669509),(1340,32934028441),(1349,29976777892),(1350,7259958248484879),(1352,48848043),(1353,1215976771597116331098288),(1354,3140073351167106063),(1355,3826243860230852632),(1356,34007776439),(1357,25684432527),(1358,12805218008616),(1362,16312468332715),(1364,7894102416882237),(1365,4041780021495364120),(1366,62740111),(1369,1792709036090150429828),(1373,8882981861120536),(1374,13449243309403695),(1378,6633810856246812720),(1379,13414058937318455),(1380,8882974875763224),(1381,17349579210881),(1384,16520080302632),(1387,34426170043),(1390,66422459),(1391,4185192348230111782),(1392,26267918565943),(1393,4185542257601958439),(1394,32935873173),(1395,8385296055686671),(1396,3753194564818591753),(1399,8809174864835733),(1400,12806291751487),(1402,32263462030),(1405,12528168238651),(1406,24206461151824),(1407,1164166402246608182312),(1409,26882151046),(1410,2021310158606191110),(1413,4620287241299982344),(1414,61437099),(1415,8389372021939914),(1421,14320680929416),(1422,4042416647729092680),(1423,32274501324),(1424,1024624368480483019780),(1427,6838365628992644),(1434,16383070518923),(1438,14179610992262),(1441,33885641449),(1444,17624583206575),(1445,2236279510273802961521),(1446,66421435),(1447,62490254),(1448,25944206484),(1450,29847547545),(1455,30115183768),(1466,4042415408353941543),(1471,63292111),(1478,29583837332),(1479,4331348916159438894),(1482,55937172),(1483,24473325199),(1484,31854513807),(1485,2328621563667356427418),(1488,30115967007),(1491,55937177),(1493,2328115854619683621422),(1498,20079519484425),(1499,34426181819),(1503,17624046330027),(1505,4620604463048131746),(1507,17618138128559),(1510,4259643996797225020),(1514,100005),(1515,67233945),(1517,4620603775853364386),(1526,4564939341284840580),(1529,8880231465402952),(1530,4547524318070089793),(1538,4547524318070089792),(1539,48055961),(1540,14113043211438),(1541,4295746193206367394),(1542,31317642895),(1544,6803733841534105),(1545,4367979984658203810),(1546,7444458926604590623),(1553,66431641),(1554,8882984559106656),(1561,2021525393510518287),(1563,15835324567191),(1565,12885122160547343),(1566,25550480427),(1567,25146777241),(1568,57767577),(1570,1792636978496113550468),(1571,9023649162027695),(1572,62217387),(1575,17349178923185),(1576,196477),(1577,49114783),(1578,14317711826952),(1579,25945780884),(1580,7858231926880297),(1581,4294230028402379918),(1582,58004612),(1583,104643),(1585,93849),(1586,64072388),(1587,34021169339),(1588,6486524062937736),(1589,16798747553943),(1592,67238636),(1593,66443457),(1594,8460704723598991),(1595,13378666515169851),(1596,1173569424516829970999),(1599,25140472974),(1600,1107140692626651061240982),(1605,1182883429637264535607),(1608,4294759441364491396),(1611,17622162819200),(1613,67238587),(1615,66437840),(1617,25953123993),(1620,26894234249),(1621,25684435627),(1622,7857544456337449),(1623,32124524170),(1626,3753902311007867401),(1627,31049995914),(1629,16241463478332),(1631,3969724634148972676),(1633,4006810747964042377),(1634,3897667040111047316),(1635,27017947271),(1636,4566279586922726562),(1637,6486037373407781),(1638,2180036227688785266697),(1639,6768202503454263),(1640,32140284590),(1641,6485626675287065),(1643,11688991352199753),(1644,16524543891627),(1645,2365587003511287672994),(1646,8880641364999695),(1647,3501490389229839492),(1648,17418425025689),(1650,8706370129448601),(1652,29978878017),(1660,8530729735642279),(1661,34021406387),(1664,3068292482136298511),(1667,48062111),(1669,59091573),(1670,32002907853),(1671,34019309239),(1672,14043917932164),(1686,31318429318),(1691,30256766665),(1694,16589229743758),(1698,109210),(1699,109243),(1700,8914999500674182),(1701,2364179410627099641865),(1702,25144671894),(1703,30916562575),(1704,24473325193),(1708,2198483185216870440456),(1710,115393),(1713,34020380344),(1715,8531211577286306),(1716,8316176096614425),(1725,14311925762056),(1732,29042241183),(1737,8177645703238280),(1738,17625264521881),(1740,6556962062936210),(1746,26218151055),(1747,131297),(1755,6836921314907270),(1756,1182883608859946286094),(1763,13449243308617247),(1764,4185825804378198565),(1766,22279223282185),(1777,55915673),(1784,2143575159334322085929),(1785,32934034608),(1786,57750681),(1787,8808967501069978),(1790,16589230019247),(1801,8315216172996622),(1811,4293630996130062383),(1819,17209721459866),(1826,3176525669672703001),(1827,12117488454693),(1828,6204151678650900),(1830,4402422453604756033),(1832,12664283625497),(1833,32677944012),(1834,4402421487757457456),(1841,6204154121833508),(1845,4186670233060135433),(1846,32275024558),(1850,31721608356),(1859,3910212324706831),(1861,16243344099390),(1862,6204154114495013),(1887,34020356273),(1903,529930752651280512196105),(1905,17209454072986),(1911,66446017),(1924,605636028695670863459895),(1927,29039080072),(1928,9024614859103403),(1934,16246161098813),(1935,15966585571432),(1940,8316592448919611),(1957,4618382748631463471),(1967,25549692993),(1968,28362481289),(1979,16929735394966),(1980,31457640107),(1981,33200091796),(1985,300138674135202012910626620570),(1986,16934844335766),(1990,34426179777),(1992,62496963),(1994,10460544131608),(1996,24607800986),(2006,3500503713500958852),(2032,2180253316437645759038),(2033,17626200896683),(2037,17615853013120),(2039,17209723298955),(2040,62223531),(2041,49888918),(2042,8390129546748476),(2043,25550470806),(2044,4566173758384342178),(2045,13081847623334),(2046,7894510834319400),(2048,48050824),(2049,8495681052187332),(2050,17418838718651),(2051,4186670233060145193),(2052,16589229743775),(2053,27836912270),(2054,16383070510219),(2055,13837351070856),(2056,13353362459780),(2057,32936923333),(2058,6838846670838916),(2059,8847113526539938),(2061,33734350474),(2062,22860613667),(2063,16383207117454),(2064,41757838),(2065,63292124),(2066,14678217186379796),(2067,17689007448750),(2069,4511425704490522266),(2070,8918919739434642),(2071,16520376848465),(2072,53310635),(2073,101029),(2074,64073941),(2075,15420841304653),(2076,566865534806481813436712090),(2077,14937676148390),(2078,17624583200415),(2079,17626208789197),(2080,64072345),(2081,3378081971188360838702),(2082,119461),(2083,8811378329094810),(2084,4546392705315143743),(2085,66401428),(2086,1921456566119264700936),(2087,8812409389685402),(2088,17411173078170),(2089,17626206411451),(2090,6131381671790948437),(2092,211839),(2094,34426189044),(2095,115408),(2097,32271041064),(2098,17349579178536),(2099,1163753641890540521332362),(2100,31319215759),(2101,8705408049162376),(2104,9024618899032796),(2105,8425382912549550),(2106,27702418575),(2107,4511425704497862283),(2108,13378874293663803),(2109,16655125669529),(2110,31855302282),(2111,17625266885304),(2112,59061396),(2113,48050836),(2114,25952075418),(2115,6886012574027243039),(2116,15418966473280),(2117,123617),(2118,34426189036),(2119,67207870),(2120,25550483114),(2121,16867739141282),(2122,17347414390849),(2123,12530331976255),(2124,16524545215688),(2125,17626207205563),(2126,34426185915),(2127,17005177570466),(2128,32262652513),(2129,25953123990),(2130,49901215),(2131,26213909017),(2133,17626207217372),(2134,16383207119558),(2135,10915890115400217),(2136,6204150064892424),(2137,1035020967602979360265),(2138,16524007018663),(2139,31998188233),(2140,12393710260369481),(2141,48312968),(2142,50687647),(2143,13288006053552),(2144,27026076295),(2145,34410422425),(2146,50672264),(2147,52499078),(2148,66401433),(2151,52502153),(2152,66418324),(2153,32941109914),(2154,13449243309403679),(2155,15830219565193),(2156,1034912703361620658697),(2157,59076249),(2158,29712021170),(2159,13700725567154),(2160,34420649625),(2161,1996074744839839223940),(2162,196399),(2163,16593392079502),(2166,17419644029660),(2167,17624998465240),(2168,34423795863),(2169,26749511816),(2170,4258729892171250748),(2171,34426189020),(2172,4620603913829713058),(2174,4619860081033377833),(2175,16522780684400),(2177,2364142396675182580260),(2178,16792699367076),(2179,3320497155124253221),(2180,3027305320353377849926),(2182,32797451427),(2183,2996169749554024996),(2184,34418833624),(2185,34423820441),(2186,34410428057),(2187,25543128217),(2188,26268053304887),(2190,34021169307),(2191,8918925657080994),(2193,605636407174237379393055),(2194,7612493356935304),(2195,2273154701721233337481),(2196,31184733832),(2197,16933231366806),(2198,9023509438744704),(2199,39916166),(2200,25144671886),(2201,17419109262025),(2202,4439684908055106198),(2203,65877140),(2204,12599194104974),(2205,12599466743455),(2206,26480808582),(2207,14177458527881),(2208,59095233),(2209,48318100),(2210,49888921),(2211,4367980190407951522),(2212,34423795353),(2213,13449243309435966),(2214,6836922120737924),(2215,11795577820470334),(2216,34426185931),(2217,7226772282758794),(2218,4331844943832257678),(2219,14321487261326),(2220,598288106006883776978568346),(2221,17350254516970),(2223,2143648697429511974532),(2224,2365749485080650286242),(2225,4331844944100693134),(2227,27432923273),(2228,16592989691590),(2229,8811378329098372),(2230,2309344500429298928772),(2231,2310318100881632815),(2232,8425172988432046),(2233,34420657848),(2234,33885903591),(2236,612804715951486085588665498),(2237,13764333998724),(2238,13414058934171183),(2239,13770376155782),(2241,59089097),(2242,16589230019214),(2243,53550724),(2244,1912738515754624294532),(2245,3176308505523016201),(2246,3912691738511876),(2247,30655221957),(2248,3527064215588527993927),(2249,78472),(2250,16524814698700),(2251,26887393924),(2252,4331633837868157064),(2253,1050361397102347095970438),(2254,32939022533),(2255,30115967041),(2256,8811376986659482),(2257,33200091784),(2259,41759374),(2260,28507736741),(2261,13449243309407287),(2262,7226149638835332),(2263,3500961729889246852),(2264,16799957872823),(2265,16864778488452),(2266,28507738309),(2267,2254762353580395565220),(2268,33618519730),(2269,14869359047304),(2270,16383207118025),(2272,7613593002780804),(2273,605635974511324186832409),(2274,1182883853432964804127),(2275,605636534156079893880397),(2276,605636534014242895994942),(2277,67224280),(2278,21381065743),(2279,27824827531),(2280,2365532960315759227042),(2281,67224217),(2285,1211208414530771687661730),(2286,78486),(2287,32799815351),(2288,13449243306260015),(2289,53565060),(2290,3753896878814827068),(2291,3429218514818857009),(2292,9023786601771183),(2293,16937390539448),(2294,33612203679),(2295,2328621563323759043738),(2296,9023792653115568),(2297,43856009),(2298,16589230792334),(2299,61430955),(2300,4439367835569164935),(2301,14320815146638),(2302,1211124733666630624385583),(2304,13219822910619),(2305,34426180325),(2306,32810053815),(2307,3500820990655270020),(2308,33737497771),(2309,13764332950150),(2310,34423820481),(2312,31730014915),(2314,32399262391),(2315,17418428455620),(2316,6697905175475338),(2317,50675353),(2318,2292234433139606076),(2319,17418436285572),(2320,2021311946117892623),(2321,8459663710420080),(2322,16524007018121),(2324,15696548432533),(2325,21381067406),(2326,53565093),(2327,1173497928013821269006),(2328,13378874296015425),(2329,57767572),(2330,57747603),(2331,8811378329097365),(2332,14250881662618),(2334,13286388871822),(2335,17411578094746),(2336,26130613836347),(2339,13357128957589),(2340,57753236),(2341,66403988),(2343,49888915),(2344,17418427925179),(2345,15969947823752),(2346,25550470798),(2347,17205822317727),(2348,8847524773337796),(2349,27824829063),(2351,53821076),(2352,1034912775658805414404),(2353,27694538374),(2354,8388202041261710),(2355,8671741968487078),(2356,14321487256711),(2357,29712021162),(2358,104084),(2361,3735817413582200452),(2362,12393708110518857),(2363,12393710260367437),(2364,14504770435850317),(2365,8458288501137944),(2366,67224277),(2369,15418168782906),(2370,121509),(2372,6203733590430247),(2373,4619860497108357181),(2374,17626191710852),(2375,16383072345223),(2376,8601641915870372),(2377,11413562613336580),(2378,62741675),(2379,17416687291012),(2381,4185825808144715817),(2382,20075358734852),(2385,25952075406),(2386,12393711870980176),(2387,596053197844496596880902),(2388,17625265851096),(2389,31858449579),(2390,31328406153),(2391,16592452820682),(2392,66431684),(2393,6886012574018337839),(2395,23370949160),(2396,31856088719),(2397,14321487269511),(2399,17625264517273),(2400,3753903139802347568),(2401,33888783034),(2402,9055672137183280),(2404,30106267688),(2405,15418160117344),(2406,14177456166025),(2408,3842321375841801),(2410,4042487291338588200),(2411,53565065),(2412,13769681941001),(2413,4566244057059248266),(2414,32125836455),(2415,34420657817),(2416,27690344070),(2418,8313696806793753),(2420,32140284639),(2421,2180901626364667392041),(2422,20438651524),(2423,17351061132474),(2424,3500680253165605508),(2428,7825802244218023),(2429,58531465),(2430,7857393038021159),(2431,23395376774),(2432,59853449),(2433,32123735686),(2434,30917873289),(2436,10351839440555529),(2437,17416277291184),(2438,9024613790093509),(2439,11978432910473),(2440,23395376777),(2441,2180901626505864466473),(2442,4006810749037784198),(2443,33886691565),(2444,7893277783120936),(2445,31320526473),(2446,27422297957380),(2447,30915776137),(2450,4041992640100859950),(2451,7893273883738670),(2452,6849983777409636924),(2453,6555167948570142),(2454,12803062137407),(2455,3465319681634631223),(2456,31320526470),(2457,22454276740),(2458,13287603134639),(2459,32125832838),(2462,65631907),(2464,8493755160682126),(2465,7519155002404807706),(2467,4638583676236558513),(2468,6903389177123722254),(2471,81561),(2472,5769115597764849705),(2473,61164169),(2474,31320530087),(2476,61688452),(2477,120485),(2478,14870298833556),(2481,4185333223974271023),(2482,4349753514347820698),(2483,55932569),(2484,8456226908430872),(2486,59078292),(2488,6130960470659111),(2489,53835417),(2490,24736239749),(2491,8882977827226161),(2492,5372203513187933706),(2494,5990697171964953),(2495,28368792755),(2496,17349582637219),(2497,25549696675),(2498,4294124750027431051),(2499,30917873295),(2500,49903267),(2501,27020186634756),(2510,2338025325223725341338),(2512,16383207119502),(2513,7261187830223424),(2514,1182624660796196881248904),(2515,6849983639568040508),(2516,32397163696),(2519,14252499100335),(2520,9024135307039416),(2521,1182631054339324796969),(2522,17624583204527),(2523,34013020855),(2524,49888910),(2528,4294759099380866698),(2529,16318107055770),(2530,67224272),(2531,34410429623),(2532,1995749638349062213764),(2533,3483510826905657386),(2534,67238553),(2535,66400897),(2538,33737496202),(2539,59063956),(2545,25010198159),(2547,3898195630326878342),(2548,27694540431),(2550,32269247180),(2551,8178677567555720),(2553,4617889892538796553),(2555,66403993),(2556,27694538377),(2557,6849948453312692796),(2559,20080190573060),(2560,31329710729),(2562,15418966450752),(2563,39917193),(2565,4439649723683007655),(2567,16040144767620),(2568,14595412502537),(2573,34421983928),(2577,9023439911321660),(2578,20574709896),(2579,6885977045511994415),(2580,595841864647958121852769412),(2581,26883461766),(2582,12185803234954),(2583,16796599274132),(2584,4331810036352915595),(2585,32810306185),(2586,23802486409),(2587,24869933700),(2588,8050397425685),(2589,17623372870292),(2596,17350254254769),(2599,57750661),(2600,29581459094),(2602,17411710999700),(2605,32128199847),(2606,3176526907431739439),(2607,50677401),(2608,2996169743513440806),(2609,17624593182904),(2610,64843929),(2613,7825802248416918),(2614,25010984591),(2615,32124526239),(2616,27832180383),(2617,25144671897),(2619,4440141891633508489),(2620,4511425704499688580),(2621,34410426031),(2622,3735749041336172175),(2623,2310319202811289102),(2624,67207856),(2627,9024135441248933),(2628,66421424)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32105,get4 s32105 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32105 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x373a3c6020806a01e8d2a13683f21128446110812a7e79d626ec9f7e71882de77e412b2708d2a31f8c9205a8a7204a971a87389c225988ce358857a6e99c5a7559f8276f9ded15eca5e1e597e905ac57a2598a46213a4a605a457b2428a0205ac2b687996bd047e13e2fe87da1f8896502cd456a36811e05a80b202e88fa8518175051cdc634a87167eb9f8e75888827a08c4605184d63cf9a5a77e841615e9c62235986676f834a6ec9f3e1a4c06a18080e915ecf3e1359f8e7eb87a297fa17a09890521949f662c18f421a441477a08c463719f8e6929a4234a84da0fc8f3e0519dfa2c99c62235986676f834a6ec9f3e01a80f220985792c9c3f2a1a845e6ec9f660d3809a3d08b81051c3f23719f8e34aa0d21149c627d981062358f4230c8b264658ff6051a18e6ec48831c59d623719f8e7eb8d2a044a3c63cf806a0209bb27df880222084d63f1a3ee548945677e8c3a05a834e6199c61220dbb275884da1109dfa0d38c324fe471737187162f184d62208949341cb0650d48833cf8c322ea8b322208c1e0ce879a341a5fe1fe9429341e17a2c196e92f1c7161368dc633f8c322ea47171c58dc634a81128f18f3e01e806a0208bc61358fc68fb95225158c3a05a8c3209b8d063498e12220942a3869d666ed834e4944e1b109842a7159c1e6ad87521b3834e090a591384dd567e09ba6716834e619416b59e816a23e8a028514d2768c9f927569f766ea9cae71b834e9b882167d7952e1d48241341ddf26c69dee3fb880260b98323d898352f1e3c6020806a3718d2a13683f2112844611089c231f8c9287a8fee2f188827559f826e99c5a2359dbd2f1df920019d5a3d0834e5c5471730c87151fecbc677f9db21089c2d1c5c03e2ea8dc67c8871633f87f92f1cbc657384167194cff13589c225288822cc47fb3719f221c58baa1fe87a22528b32220942a2f184160f39d652f1de8610a9c392ccdd560f39e75252de7a0f39d591fecdc67c887163078f3e0ce87991e8cf3e2a58a76931810a05a88fa280a8a11e6dcce0f39db11c5cc665868ee230a982511fced69018f110b7c80e91041a76d3808d053deba1d983661219dc1023e902337879a004814e1c5847e7b787fa3428d0e340894a378867638680127b98ef23ab807e7b68b7a19d8d2a67599da02387ee291895a3aaa3c627fa13e78c8bc60b78c427b4884e1de85027708bd6301916645a8b324328dea1e89eb21499c95023c08e7b4853a1489c960699eb11e6e9021e68cdf33780111e6e902004814e1c5894a638847e01f8de27b7879a2b78fc91e6c07e1e68e12253a6b2349479b270857e02389661e69ed23418cfe2978e1a5fa9ee61e58ef2358d7e660e4c5b02790d1252c7160538012822847f7b787fa65d9d123188b9225283f211c847a11f9dc2710809e3168d627b68bde3f88f2e38b8e1e87c8e921d98725358cd523584c5b65d894a11c9dc211f9c4202783f27b79d122e487fa34a8d623169ed9358e5124344c5b3438676342847a0448c6230a8b720ed826e80b8516193494b94a9975202c34e6d947fb0b982ee65d471705380121c587f91c9d6962f9471720f8ae23cd8c5a5db99765e6847a1db8f2e38b8ae25db99763cd8c5a5e6847211e90920bb87163b58726358902650347273168bde3ff8f123a48d121c9894a5a593391c5cae23cd8ed63cb880a1c5901d409d0260d1835e7575027733837677d47170b98715407c80a34386763428ae23cd8c5a3cb99760bb9159202cf2e2b88f36316976e5e68cf62024ffb82285721818e3e3ab4fef77c888277b4e075278f5e52647fb0048e066d387f93f9e90e3ae4fe31db9595358cd6235a9f9d023cbc60234fcb94a9cea3edc5728198f0b2cd8b3a8018d253b2d44250f8f6250d4ec381096bd3afd3b24eb8f624e94e132918e11297ca5e1e59809381e9023814e1b0b9a125384ce12a314e172bfa851381e1163814e1314fa1dd381c74a0044def8a6a0410aee29a0ae474b1d28de784494990fec3fa70e83f670b4d5b123876d0fec3fa6804d37180a59133ac64237e851d337d8e2565414f004814e6d398e21fe4be74ce93763dc93692e3c07299947fb56586061fe4a3b08285bd270ca3a2704b832f6a54d2cbc11e05b87f24124b2b54195023d894f50a9c2a6525408f02389b61f0414f053a08a3744b171e59f7d2bacf629114ad35c7977913ad70e13a97012ace86e1dc4a5f5f997e128eca3a6148f666134a3b3df8f7261549c35fd97fa3d897ed1e6ca322b58799257d4024e780ce52947271c9a3cd23be3a62c580f922ed15a84f8eba2768bf922cc0f203e8a4e8fc483f33d8f2e202c546825480730f98651fec77256547f70e3835a77d47f302c816d1a1c6866ee9aca0699b7d1efcf625b9474354f8f62551472b6959a2626598f90a9c2a654046c33bc81a51a1dbb23bc9bb90c9c32659346279929749185c07e8c345bb16e9bae0e19f3916ec38e0e29b8515fc9c24a344eb3d89711) (ReplayFast.packedGroup 6 0x4b8ade232a0062a28a7e21a8ffe117a28a05b87f200c80ba3f84fff004821221394ea18280d53fdc1322b7a07e2a588ca611a81d26ac08e1368fee2cc801216d811e04c8ade0238dc600484da3fb8b323fd88caa078f2e33d89aa8254ff72a5a11a16d4fef047a08a04c801203c80fa00c80aa07c80ae3fba81ea1989822698e3239c8e922138a0a681a5fa6594fef047808e371a4222b788ca2a28a7e21a8fe330a8a4e6404fcb75983ce7a14b33023a08a37180120479bb600188de111844a3f59ba26ada3ea3d088d6601985e3df985921dc09a43448371038ead10bc8767e89c5e10b9f611a4c0b69314427297879a1a484262039bb11a4e5a220d9ae91a1cb327df411f1a18e3a04741a7069869138ec07e3fe46937de88126e941a71ff88026eb411f1a181a60478d961a4845a1b0856e17c8ead1a4c68604798e21a4440f819853a148840d1a4c1a601fa06615b8d960048f3e2138eae14e852218280ea103468700481a604798e21a184d63cfa60636586924944a831e68a5e2c58d262a08c591a4c2da2978f3e05a869204a468700481a61a1811d388dc5e0d49c1d33fcb065024b172de8b867584a5f2979f9d2a0c79a349a6c616b84122e19b42204a1b126fdf8a75683826ea46876388d9621386864c0845a96e85f232346871a184d9213c84e7fe8f7e3d997091a1d8e23658f3e1a18eae26f806a18280e926fc16a494468711982da349803e0fc89c23658da234a89be6b38e228ce868526fc3f22708d2a2ef8e3a1a1ccfe1a18b161f848df6ba9bb220dc3ce6d045af73c9cce1049c1d04ac8de107411f04a8f2e15b812a2b88f362a5976e069801204784d69048f3e3f28dce358874226f83320ce8bf624289669e38a822a3875216b903620d8a4a386cc8e96449bf1358ae23cd976e9048d623b68f2e33d89bd358cf3e042a5fe04d807a92549bf3588f3e1358d261d089be23d953a05a806a03a828e08d876926fc79a3cf84d634a87524bf89be0a3807a14d8e1a03c87ee1f893ea0d98a5d386ce1a634a6313f2cae23cd976e135a4123cf8cf63719a5a3588d06252c94a7e34d631fe810a3584c8f3239d5e6ba839274c4c8f323837a0df9bad3f1d66e5a38f725a04c8f7ce83826e14c7f7e89e7e1089c5d047c1a604a8ae23cd8eda3cb98be00f999204749bf74c93627cf411f373811e2b884da11484563cd8a963cb8c7e8d382b68f98a02242896626fa4a531fcae233d8bc72af828d26fc9be8ce48f779c9d520f39f65047c03e62f8ae23cd8eda3cb8e2e047a1f1237c3660d49d311b0c3360cc8b3600585711a1d7ea602412b04aa08a373807e04d8116042a08a15ba0663ab860aa03871627689fe3f9440f1038686237836a7e79fa672c86c27c748df77e9e0272186c277448771e883826ed9ab610b9ba11e8dd66707842e75445b72379251102c0a201b840905ac5b656f41470cc833600a996d04ac012069812a05181691e6c79a77e41470518f3e13583f234a89c223d8d2621d84a21e8806a04d80f203a81021fba1c28d386f218487e21e68c9231f8c8e2138a5e2f58c060d4916673c90460e74a5f75783ce79f47e37e79d629109df91e8c9c21f889b68da87a121dcd2a05184d623d8f3e11488768f9a1c20cf860a4cb48773cf803e62f8dce21d8a4629796be870a7ce0cf80822cda0226f19005297ca460ad8a069298eaa26da33921dc9669dc96be870833e2158b36242a31e21d8a5d23dc9c2115810aa1a813601e80825ca87a21f8c7ee109879a324884e16dc7e20d4836a6ba44277eb9f9e7589e826ec9dfa2e1a16505ac12a00481a62f181463738f3e1098742349816a01a80ea03ca1c225383321fe943616d8f6251045b766e95d905ac1463cf84261d08d2616d87fa05a8752386925105ac76a34d937254a816916dcf3e1d0803e37383320cea1c217ea42a2cd8bf6a3189668c7a01a28c813601e854a16d85aa23d88263af92520338f1352e8ef352d8f6252b48f73bc88f67e79d620e09bb123dcb3223d8f125d5975d3c4cc923d897613bcd67e54e96765a29fc259c474385e83329dc87fa41444270518dce3cf810a109a5fe04da17a2b1807a5cb8ef20b7875272887424dc87e210784160d49cf11d0c7425504ef3414a11d386c41e1f883660da9b85384ca722a68d63a278135349cb827184bc713681a5297d72a1e8c9c21e89f9e6ec9f7e2038a5e5f98d623d9983d1e8cb3232487a12e0dc1e0f39c392c9c60aa3148df3af80ce220d7e652b484f5c197163dc96cd209db426ed84226ad4627189a64e5dc8f725e047e37579bae0d39df51e8c57a358440f7de9ba60da9ded0b7c7a20b79dfe1039e851e8de727da841677a4427867894e9fc441f77d9cce0df9dd90b7c4261079db105adf6277a836a6e8412b00481a60518dce044a3c601a808204a84d6515952209b8f3e05aa5fe1c589da27f82de3ae875290c471724288de25942df27689fe3ae852a3aa416b181928104ac146)) (q (ReplayFast.packedGroup 6 0x25c47ab2978b161e6816a21d88dd047c11e01f808e02c8ffa13b442734e8d527eb411f109808e1ea80b225b89761f5811e11684568b192e638447ab023801202c811e138845a1108456037894a53d903e80f867d1e8c06a8cb471f7589dfa0d29f3d188d4e67cd411f047842702c84e2023411f10380b20238f3e109897625b87d6047806a8978136183988e4b9411f02380b2109811e0b6844a8f1a2c601ea4d9047c0b2188811e0049252237879a0d39d626128c8a3da94d10c6c31a49446877959f3e0f39d31109c622047808e1038f3e00480b203782da118868625284261afd5a25024687470a25d188c11e16bc01202c8b29164c6061024427237879a0d386bd047c08e3cf98be00f801202c8ae23cb8f363b6a79e38c8fd6456a33a897859225284260478bde037459325d8c268cc44272b88f363b68f2e4568fd60fc894a109847e119816a16444273f586863cb84262378e92309880210296dd164ca82252458377c9e7a1059f91107ce16833440f02c8cdd102c40aa309dd9102c40a0d394ea74c440b6ba834a6e1431b0c68d327589dfa0d39bb10c6ddfe759834e6ed413f0479f8e3549f89047cd5e3599f9d037c0de7e48d327e340df3518d5e7eb40d7434816a654812902cc13e04780b2256808e03584d60378dce90aa5b904fc11e02c895a02380d613581322b7813e822a06615c8f0a373413f04780b2256808e04b813e65787f104fc08e004811e04b80d613580b2256a42225280de04f831a987a4be102948e2c1812a4c5431b297879a1fb8d2a349831a16b835233f431b297879a2f58b1630191663ee809e0c683b318181290e7e79e03a413f1e680de2978bd62c580b21fb8d2a05a8c0e45a901a454811e04b801202380d6135871e494887e34a8eee5da839d037cc3202cc0d604781323fe811e02380d602c84d6037813e54881461b19812164876904fc12e00481328cb84d61c78a5e0ec8da22fba5ba122894a0cea17a34988121039426529813e4f2440f219a5750ecca5e2c584d621f8d2a373894622b86921a19b9a20390c6435913646093fa32383821d49d6275987a2754839e31e91750e7dd6273c8c4232540df047812e004813202380d602ca32e135871e0ba8dc62faa6aa90885824948f12033a0023af40b302380d6135811e04c8ade02c8fb602380b20b68da236580d61358012047812e2528a5e20d80de03e8cfe1838129037c16a1c788125b687be5b840b3035811e04c8ffa023811e035839e135801204b81322b78d2a02c8dce22b80de03c80fa86780920ec988254843b31e687fa2978b16183812a43440df21f871e037840e1e999666479a2a0ec9a39103d9626469a2668d83b3203879d02cc4d604c8ade34a8dc602c80fa86783b25159522232a6cea0743b325287fa34140b304b81322b7871e10383b2515952280d80b230e88ca09ba81e71b99666569a5268c9866637440f1e6894a2c1940a52b94ea0d380ce74c860e3af439f135812e2b78d2a3f58f2e33d856e0e78dce22b80de03ea19e0a3823604a841d037c87e05a80de1c7439f3cba07e2a58cf62b78dc626a40d702380d60e7845a136439f103808e0358da2365839e291a06646c8fe50e7c012047808e03582da1e68d962978bd62c5862210387ee04c8ade34a8c064598fba411879a2978bd6136884e0fc8466118816a04a835234988f6a1b9d6273c809e0ad8c4204183225af839e15780e208d869657d92ea0a346233cb856e047840e2b7808e0358da281f8a9623287aa3b5a0a60b6879a1368d9629787ee34a83f211984626b38d2623d82f29109d2e73c862249249ab23295ca0a3440f047808e0358da29088d9600484da342845a34089aa0b9856e87c884e3aba22603e840d26ac0d602384da1168d9600489aa213816a04a860a03e49ab0238da2047883704c8ade81f8f2e2a588ca38ca365035c11e035895a1fccc32373441f3f5841e349809e1e6441f34a8fd6297879a1fe8b1643441832bf96bd037ca5e1e686862c58bd62038181035c11e0358dce22b801204c887e34a808e13683f21fc8212107845211084568cb89aa23d8d262978686237805a025880e6e690c643691363fa80de0e09d667588c3e2f4a085107c7f203588368678b3226a8012213860a04ac41e04a9f3a0d29d5d2cce34e047808e136a0a63f584a287086f120dc7f2047808e13683f20358dce22b8d2a109883626ac56e8894837004816a21347f3047808e13680d6373894619d812e04c87f20ba845211596be09882b91fcc11e03e808e13683f20358dce22b801234a84261fc816a15b88351fcc84e00444273f58f2e15b84261a1471f62698961e988dd035c11e0238dc6822801204c8ade1368fee26a8ff61fc82ea2faa0d2114844223d8c2a6058de61c780d626da81d035c21223280d629f85fe0b347f3047808e37189aa3fd84da3fb8b32822801204c87f2a07a0822138e9253a9d320d39dd91fcc11e02384da2cc8dc6908a08a) (ReplayFast.packedGroup 6 0x363826a2138cae3298d8a31292be0fe8fc63438d0a19da5aa2b8931e2c3400f0a0800e1fd808d003c00e0a086ea05e808e04f8c560bb95962f9859220d48bb0279609164d596047826a0e18072946428304f808e05e8c5626a828222e8cb90a0cad2023813e05e89aa95c969e0038c560bb9fe20a08cb22b6a136164a13e456a4ce24e49ab05e84ed20de83620d44b712da1425248f6e53f428332f8bb284e417b023a50a003808e0a0817a22d8ddd1edc02a905417b04f808e0a08cae32a800e31582ee05e87b6135872683e47b7023828232b800e21387b613648bb181a83505ec13e023800e315816a05e884d1c9c042a03a13e6ca428302382821c9489b2b8934920dc8ba3ab472704f800e1c947b704f808e95c89aa2ba472796b816a2a0417b135a3ed003c08e942808e04f800e5df8179003c72605e813e0238c560038ba232e9fe25148ada84d826e86987690ebc6c61b483ad1c9c08e05e828320d813d05ec7b605e808e2e8813e1c98b52047889a62c8ba23158cbe4bb99d60a0489b13b87b705e808e04f8daa7c887b6226808e36b98b23158ba23318c1e2618dae36a9f220a0489b0238c560bb8ba236a9f22189417b3098bd62cc817a023813e8328ba23159fe25148ede32f87662b68899309cbd62cc817a04747275658c560bb8cbe12487267fc4bd72cc817a04f808e36a9f225df87b730c808e36a8ba231582ee2138cae2e58bd65ae8c7a1ed96c28f296b52ccc08e36b8b32164c5928314b3304f808e3158dae2e88cba0038ada047840a3a48f323b7961920ddfe25a498911fdd77e04f46eb1fd8b3116bc5ae3da86e90c6c6060c6440f01c88350e1c40e0e19dc12ccdee234e9ed91fdcd4a35a9fa10e1c40e1fd9b190c6c31a6c69dda0e19dc10d5c35677d838a77643570d5835e7ce4b172b8a2d504fc13e2b4e50a02347ab2c19335188d7e224497fd16bd50a3dd86e9160c7aa2b444eb3598d467e844b785094f50b6e2c60b68a722a5a0e1124ce1e46d42db32f8c528b1413f04fa0c604f82da124808e4fa83fa4948cae358449312d813e0b684920fc905234d87710b7c2de83242db04f82da13884b6832860612d813e0b7c3f21da90529e7a5910b6c4b604f808e36e82da13593e90b6ccfe160413f04f817a01a826a62c82de0b684ea658834664642df12d813e1dc42d72ca8f763da950904fc2de12d808e16b813e62788b616482d61888b061bad4fe53d8f5e53e413f02382de16b8ba213884b616482d6a1a969e04f86222c186ea2318ca224e8a4630992864568be124ee79e03e46eb3cfa79e89745af05a82d604a44cf04b86e90b7c2de09a817a16b84b50b7c08e12d8dae36e84d604aa00e1d482de34144b712d811e24e84b605e806a0b6a14213342db09a817a62c99d67709d1213a82d912dc93a2c584b62cc4c7b2f58c325b196ba24a96b52cccfc633784ae4fd46272b88b3112dc93a2c58c7a1898cde12d8de5337ddc278c84167b84c7b023893a09a817a32b806a3cf8c4330c80f12f5cae24c78b312c5cb162a04b3330799928b0426b4099dc29449ed905ec17a09a9dc12c5c93a1258b16042a19e01a81362568c323774b1705e9d1a733493b24e84d92c3d15a8b0493b13b893a2a0808e36ba86a05a493b24e84d92bace2270b411f0478aea3e08f6e5c24aeb5c08f725c4493b2ba84ed04fcba2912813d226ce923cc413f24e883a226813d2bac08e36b8aea70b9c1e71783522a04aeb26a8a834fd940a3dc941526ac08e36b8dba05a806a8038a822358b064a189aa5364a8377f9fa20d49d6526ad9228fa803a04d423302a823217d823e98a430b0c29c4d16ec5ba7b69eba0e49b65134c4d27449b660e09ed921dcbae15c8016021824e998442f323859610b483703d8fe5202c4268a447fb21488811fccb0626f47e350e94de33995051efd0524ee400b1018cfa00247ab50d8f6a51047471d1a8091e6c0a647243fb0fea8b916bcc3286180f9109ce723a3842513ace7e3a9a86e109e24e22c440f571835e0d69bad0c6c31a0d683566e1431b6d983627ae42db0d283467ae417b09a880a7444163980a6a62f08ead04fc90a25c411f5b296c63da96d1035ca462149b268b840b325ca51e25d408f02380b204780d613b81323fe40d702380b203584ee138845284740d702380b203584e1037d3ae3dd93a5035d8e210380b2004808e03780d60b6813e10987bd04fc3b213a40d7037840e02383f26388012047887e02c879a2978b162f5816211884664708d26035813e35488ae7589e827df8352019817a2c3903223790ca94980f9035c012047879a02380b210398e203781621198d2602784624708a5e2f58b160fc887e1ea80d6434a25e1fb83520298c061f89cf27f9916a31094f64548aea325416329784260fc87aa0b5812a13a40df03787f202340df16b811e02c8012037816200485ae63883191fcc40e181988d16bd8e216b416320e81611efdf9e34c9fa1058c13203c8162))) (q (q (ReplayFast.packedGroup 6 0x3801a1dc90161db402b12489c1006c00e00680aa03d9aa26968469006c0d604f80f6003808e00a801a08742332cd878d006d2523b28dae006882631f83829428725006c01a10b8145087c02a03d84e100ac0d604f80f6003802a023414f0b0938500ad69e0ba92523b2830a315801a3f384d22fa8ba2696a6aa67c8986399802a02f94aa0ee8e8e14640d703d800e2fb808e312a0e600380f696e813e023814e36080d617e85ba49440d70238d8a3608c4a04f80f603588821d29b665749ed9053c0f60ab413f03d800e0ba808e04f8cae2e598929428f3e1aa9a5a0ce83322fba1c205384da1d085fa386414f0a0830a134967290a8fc504fc4b603d84e2023800e03d813e087a50a134814e503421f22d942e8cca7da1aa89829dba5f104fcbea2e89a5a9aa8c360058036030a76e17e8a4604f99a232882da87140f7003839e08c840e03d9596087a3e503dc0f6003840e08c839e0ba808e8f987a213b8a4a8708dba32b8b962158c11103c08e03d84ea9428dba0e7823215e884e26f840e230884a0698881103c39e15e808e03d84ea9428dba08c800e114884e26f840e3238cc63cf8b4a0cfa1c2168802115ec08e03d84ea32b8ae23268ca600382ea9428dba08c845a5a7839e2e58b0e1aa8bf621289062a089be069963a16b94ba3dc94ad13ac0f613b823300380f6116969e114839e02384d613aa3e61e88a4a08c8cc223088b646c9b2908cc00e1e8a3e6292808e0ba857a23088b621089e627c8bf621582327fca1be37d91b515ec57a17d876913ac0f60e7808e135800e116a50a8318c8e17e857a22d89be1fc84ea53d457b58f8f3e0cf420f16885a503dc39e003820e02a80f6897821f02aa1c22938b260cf417ba0da13e83f40f703d821e56540f7003839e083857a02380f605e8ddd03dc00e0e7820e15e80aa023806a897a32e03da1c2215833e2fc932e3aa8e321aa884250b88b61408a8a8b1457b02aa66e11ae1c2897421f003820e02a839e5e3833e2fc9b2a897420f0e7808e083a50a134884e0e7862615e820e08742831609e3e2038281087cdde003808e32b8a8213485ba81985f238d88568a88715083c39e023a50a13492520e7808e94284d2189857a37788b6003978e215890e0ba8c723268b963cf86aa81e8ae29e787162a28a7e2168a96045887a8a8a2d68738e02007820e98a8a0e3a5876611a85820a08e2a4ffa82254b821e44646270e7800e023848615ea7522a0a50a134457b023839e94284d2831449315e88810e7c39e003849202a806a31044930e78c32023849236a8dae2a086262208de6130a5822308ba9189c39e003808e360969e18944930e7808e36ba9010e7c39e13b800e24e808e1248cc20038bea2e88c3625d88c258da8f6215497702384921ee493ba3da635124c00e0e7845a2fa808e0ba969e1249ff23cfa8f699848ff40f94f50e7c4b6023800e2fa8ba230d82ea5e38856998a636005803623f96360b7a52e88f839e3cc48ff003808e5e3a66222d8f3d160c5826d9489722d89751fec5fa323a0c9189cba20ba8c9a189479f16b97ed1e3cb4a33147271c99d6504fc2ea2fa8c36291813d1c9dc1e1089cf1188c0aa293a335006cc562ee80190abc00e0ab808d16bc62224a89165f745836d083be6ba428375582827b4440f0238bb610381a61fe440f27689fe95443b332b8b150e1ce368a8431b2b882662a842df16b8b2909aca469f7413f45699b5008c2b65af400f04f808e0038c4a0b780220ec826a160831a028840e1818e5e63a87650c6c08e003813e0b780220ec85820e1831909ac3b200882de04f800e023858209aa0c5160cd5a668439f38c86a9053c14e35c8d667b6414f7b58d6a7e2402304f83b2008831a023839e00883b20b7813e00386067c6814e41c83fa160439f00883b20b7813e09a831b7c6a0c905ec06a22d8f3e0e740230ec82de04f808e0038c4a2e8a5d22f791be34487d68058cb6008831a04fa0c5008cba2225817a23f8a722a28a962c38f320088ab210943b304f84b50d5c0fa9768a4601d88410b7c13e02383561c9800e312878e0ec84e20b7860ea37a5910b7c08e00383561c98c4a04f878e0ec82de138478f2ee9f1a32e472704f84ed0d5c13e023800e3128ba26688bde46f8d129d782a1053c3560539ed904fc08e0038c4a3638d82362813e1e387261e788c2861883703ea25e29180ae210479f3318bb290647271e3806a003808e360813e3128ca632ba43e00f87251e3c00e0238d823638386494808e32b800e3608d8e0e198be00f878e35898920fe93e91e3cae20238ca63128d0a2c3413f04f808e0038d8a3608d8e556878e25a8d2a78f92be042806a90f81361d2887e2309dc27449ed21ff879d1fdd6b65b98f725b6478f023800e3638d820e18a8104fc08e942813d1bac2aa5af4593098a4010a0c3be79d417b1e2878e8fd413f003808e3608d8e09a813e6248d0e19d808e2138ca631282ee34297b504fc08e0038d82) (ReplayFast.packedGroup 6 0x93a4027009804619d96fe4a340271e180264984047011921a4a6878a2b28a3e00986762be8946098a39641f9b124d48ac22c48f5a243a8e248e8d5a49892b24a9924684b8aea49b4947009a14e498478b00980468cf92611e1c04648340430f89d29009daba0118b521e18b4219d8afa009804209898ba4d4478725198be2b7878609b8676138a4726ae80462d4478719d87861e2a0063638a61251c02601081362d09aba0118b5e2d98ade2518eea8f68b535d09225251c9461b38621251c9461b286212d0e9121e1867662fa42e2d48b42138a75e30d87f9357ca4e835a57d011c6762be96aa2d9804662f8ade35798821474d5f62fa6e6182867662f8d5e0098ade2be96aa4d482865ea879133eccfa43e9e4e0f49f11358c1be8e04d5f18281be38d8551270c73a16f494719d89c22519345356d23a12c9299354c86a38388c9351ce3e346855934ccc3221448a338ca5620988afe2b5898256b98ce3b78f8622848d356e8d31192ced239586490a7d00e079825e0a788d2449464b079825e9a1864934ee49e189a77117dc1f617d8e621704d331b3a48e9254d270d29df5341cf8632b98e133fcaae8e44cfb43e83c20f79ead20bc81e20b8a09337e8463379da20f49d09337c3ca0f89ead32dc2c64874423786834e6fd44171059cc21089c11105c42a1059c15261dcd66f8a09a6bd479f261879d31fc3d27054c7b12c8cd60e6a3c21a8a691310d45618f9dc5309d9a66b483d27284c135489ce919fca22952448319f84812fce1569484bef3479c49194c26e194419b3e88011065c19a0658fbd074c1d26f14be717480ce0c380fa6e29b163f0a8b65cb9ab12f5dde66cd837a739494f06fa34e07b80a2253418b156818a153493b29189392eace5e291a7612cce19e1274b2b0d29b092c9dd9a7d4837a6ff40df037958112ec6ae33584b92c5cb163d797c92bacc823958f49074c1c20748ae9071c2c20714b1716097c12c3d3ae28e94f92bad98e8084ad316f9fa92accefa7014a832ac8a829f99a952acca826c283466cd4a836dea7e674a4a7f9358646149a46528ec2c24f84a0f85786ae423a355270db4a57a41cb0728a36390855a154852ea1749bf07d927d141c02e58141c726f96623da965901bc1c6090807201b85590cac6ca1819ff6848832a141a3be3f483a65a7a12526fcf763d8965d26ac4d69d449979629f4112ec4ba477494f2538241261e74652049770bca2190b6c6da0b6494f0928a4a03c801e01c9b3124ece5e89a48fb7f19fd510fce561aba84d09dc4aa10f411f09d811d21bc86e8a9487b285a2111a2c68a91744bf3db84bd1d2cbd21d248773daa8fd209e6a621d431b263831913ec38e13e480b130a56d1a4c4561a447fb3e39f191fdc9fa61b47f329d8f291edc9ea8ac4793919997d1e3d162662476739ca3b51d2cd2e57f474304ba8611c9cf5e1e447177239cc5189c16619da35d12ee1ca12e46231818761172d7d63da97cd003c00e7ba45bf3d6800d10ec92a520442f130842d096c39a3b4867212b8cd68f091f647f90a64198e5210e825a8e645bb2fb8ddd16dcce69a4a56516bcc8612c8d75169d3ae0b29499168d43e05994e1160cf763d897d115fd4b603394110facc860fa457b7279efa2659f0d13ade260d39c0904fcf5e04f42a70a984ea381451b39881f617f85bd13ac2a63db8f7a54242af57882ad122deee9788a3911acc86324962d00dc1368b5810a27ba041005c01600da855005e8561ed801600c80a237b442f172874d103cab606143bb2bba3850e7e29a7f943336288f0d0abc2ae99797950c2d49e047c11e4f142af4d082ad0b6e49e66f42af66795e50a0da1606142771a3a65509ac2067bba3120aa421f629812104fcc82994412304f8122547413f0af93a9048c2be4f7411f1a9946903dcaca7f989e22c440d76af9aaa0d49aa5023c096415401b24c9485004c012003c00e00680d611584da00380d603d801a115a63e2fd9aa202393020478dba04886d609da55e2a6a109048c45605da85a04888f9047c00e00680d611584e103dc00e035801a11584da006808e035800e11580b603d811e3638dba6a7972e2cd8b4a2fd8cc6856817605c82061b59075047c0f62b4800e00680d6115a0d21fe972d03dc00e035801a8349f19035c0d6003801a28a82ea7b0806a97d80f607d880a87040f728a82ea7b0a5f69c386224cb40d7003801a02d80d603d9a5a0478ad2134884d047c00e00680f602d9a5a035848a0ba808e9429892134811e2e58dde1aa8282931894e1fd40f7035800e00680b60ba808e11ba50a04280f604f884e565857e1348c3216085b629385fe6dba24904fc00e03d832a02382ea04f8cae3268ca662f97b504fc0f6398800e0ca808e94280d60ba811e1348fce2e88c36291813e1688e927c2978504fc00e023a50a035801a047846e4bb85828c58e2903dc08e942800e006846e03580b60baa70e99884d2047884e2e586aa0a0826a1fd40d7)) (q (ReplayFast.packedGroup 6 0x6f34c4731181069bc4bdf04280b60124a5b2f78a59411cede9ce50373988789244cdfa3ba479755f9572244956908ec1865208796521422f08b823a40d491f0b29046557891e55b504724a891655846a351a949e1a89421126c1ba35ca3f23a544971258499410c62637b443b10e949124cd49224c9495402d4963f9d4922499489165c44a111a771125c5961254f8b36d8dae8704e1b245a4f109ace5607991f609a91f9318cf6a249982a48b4b4b31883b5273c3b609e82b923cc27a1b9a47d1f8cb4a21a8e191f2cdae36d8ead1d3c5be698464b263a7d223c8e15161c6ce172441f05987bd09ac9ce1f2864908ac26288ba34e92486ee0568d71048d03e53d8122087d07e0a9412340f812253d41730bc82e606f860a15241234a4812241f8269048d50605c8f8a54094969b68122087945d048d3aa4a4812238c86e650e8a0e50341735419292525947619e907e540865e05c945e57091fa481900a42090be09a93aa07885ce161874e04889b69eb81860648a1a08a835a503426b3f9a3a505cc17286d93a905cd496398907e540865e4a48a3e2bd85f207f82be4f7a7ae0989a0e081807a09a8d1e81087e2042817202e9a4e107503f6ae94f540ec6c6848502f16f9f41409c656470501f01a807a6ec821672d500f0e09e8d3ffce329254ffb16f9e893fdc5368284ff3a0d8e36360a0b9195c60e3e38f5a06f96a27bd824207ca8be3fc826e91984ce29d806a330a3c619586521eba6a614c87893fcc60e090806a7bd8a4e1e38d4615c4fef0a29fdd3fae69e4f744cf04c84cd3f9c1be3eb8aca840a3ba8c98a9e01a8cf13f8c0023f883c20ef99193f8d9d60f299091cbe5b60449ce9099c26e099872d3f5c07a0a1a09e8b54fcf0f49b393f1c5462f0a6020904fbf3ef81ce15c8bba6394fc3a0381350c9c12e0c984e13efcae20a3a50a13f8bc288e45eb1b185ea84891067fd4fb704487a63cf4f9316f9fb53e0c28a91b4a5b3188b71170ce6208285c1074c1d21a8a3c22969405074e2fa83c402700981d1055c0260554f77009a4e50b6c0260b6450b0098509122c026122426b009826911fc02611f417b0098179107c02610744cf00984cd0c9c0260c9471b0098719385c0263854def0098ded0aec0260ae4f4b009a3a13cdc0267c1441b00984191fcc0261fc47b700987b53cac0268a343a300983a13c4c0265f64f0b00997b53c0c02684f4edb00998893b5c026559476700987653a5c0269e44e8f009915939cc0268a64cf30098cf1399c0266704be30098be1397c0268b64e53009a749390c02681c4e330099191388c0267d64e1f0099a91082c0260824e1b009a2f1384c02680a4e07009a359360c02688f4c2f0098c2d35dc0268494d730099b6d35ac0268084b730098b71012c0260124d6743b99ad349c52e1914d1b2d1a7012f9dada730836273b4bd70f88bd66e5834a6cb4bd70de834e7784ba734691c52d4dae66e183ca0f89b3e624a5d52cadcfe7089d964159d851bfc3ca1bf4b272c99d920f29ea12c9c3e20f49cfd2c5cb160dfa20d2c5dcce0d99d312b1df3a3499d5d275dfd278583667d2494f2c9894e0df83826e7494f8819d4d23fc3c26b6487318b87611ebcb5273a478b2938eb51bfc37a6d445cb04b81320e7458367791e663d439f009839d10fc78a16085c910dc9ea3ac443327589f63ac43572f583560d88b290d5db9e0d39d4d053cfa21dc9d7e3e8877205386fe0d588fe51e435790d8fa21dc9aba05387ae19894623e887726ae87ae19894120098fa21dc9aba0d58ae61eb8662414839a129866a0c382622538a2207885d24a7950a1619a8a3b48e564229086420818641991fa25e843610c843e4498cce04e94e21f2a04221c89e22e9a3a1253c6624eb48ff3e887723bb814e6ae819a19888fe548894e3e887723bb9aba053866a0d58aae51f8f623b18cde31c8dae3ab8e023c091d682ca356511494f2538ac523fcfa21dc814e1bf435705387ae0d586fd1ebc75a004435750d814e1d6875219a88fe0d5875a1d4a0fe2818a4630c8f3e810a25e1eba4c50d5c35623fc8fe2c2d556561435730c8b0a83fa2e6281895a0d5a04123fc8fe198978a5ab8be65ee48ff5e897062f99839053c6c61b486d6608814e6ae88fd28ec37a6d548ff16fa50619894fa28e8ebd1e2cb165f1414f1b486c660886d61d687521299522337878a0539d0a1388dba36b91aa7a9837e964414f1d686d21b1952233798221b584e236e91aa941839a053446b11a88fd356d45e3228c865e74c371ae90b23fc40df56480dd2d9d92664a8aa123fd65a32296311efc8fe81b87be24994c51efe06e52f414f50d814e1ef4b5f0e6865a7a24b531d68cdd2d0cede99e4aeb29da4b1298c0260bba40d265e5167ea49471968f9210b478b75389960f29e6d1e1e5220c194ee15c473f1808ae2864a18a06f8a9e01a879215ca50a876473715c9fd51cbc5ea147467719d87361cf9f3d19ddede1cb9ec5011ca1e) (ReplayFast.packedGroup 6 0xdf9cdd032c75e02486861bf833e3d680b222b875a08982520c4829a91e84d64f784a61288cce35e91ae03f83ce04080ca439919e82c909222790865d3a8be133a18225c8afa1869626300846a297461b57e964a588a7662878c0229588190f3d5b65d395fa56c433f1d790921d6809202c822691e82520c4829a1a190860f39d620cf9df90f3c0921d6875e0f39cce647856a0c9840a2c58ac6176c83a11ace7622c43cf0f39db20cfc34a15a8327277959d0c4d0ca23d42537098b820f889f1089c4d6042a86a0528226424824206ba8be38881568078971052c14a1a14227964922a17240b31d7868602484d625b88ce02ca30ea1a8166424a592052c40a040cbd631f8be60d883d273740b33cf875e1a180921d6a77202ca592897832610283d20f88be502ccf3e00f875e1a1809213583f21d6909204d8d6a040814a08980b279c83ce75440b39dc8252707829a02c42530f39c3a76c829a0d293de32295a9089d10e7099d6277e829a0d2856a02782260c4414b084875e1a180920fc875a1c090ca05283ca0f89dba0d285d9052c75a432875e42481360408f3e00f8d6a9dc868602484d60fc870227c829a02c9cde740856a027861a30d814902ce19211a4093135875e110845a11580923e980b20cf82524248136045a2aa8b187be1bfc94a1bf83d20f89cf91bfde9a0f29d89094c33e862833e1d78f5e01b85722cd82510cfc0b23e9809211584d61d6875e1bfa7720b88fbe4428fbe2c3a5922e38f3e13fa08a2cd8bf60cf866217aa5051bfc0b23e980921158442135875a1d786860b8a3e69dca5920c98f8e442432744383263b983ca28e4327237837a75842e39dca1fd094c7a29828a4a458852e26f40b33e980921d6875e094807e0b88b8e3efa066115845a11082ea13585720b68b362eb8bc2964a1fe2c391f20c98c860cf8bf602c86622ba865294142e33d78a4e01b882615c90361e28b366724253024845611082ea1d6875e1a182e2432825229786fe27c829a45689fa31f515b0e491591bfc44211583ca0f8837e70f829a1bf9b56456c2224e0a47a4ed46ff0ba89f9094c4421d680920b890ca1d786863e984562fa82521bfa3e69648ee60f283e228e4ee727c829a3b98c7f6b683d26bf49f331f9c250b8c75e11080921a18fa6115875a4568a5e2fa86fe094a3e696488de0de822275482e270742532fa875e27c8a4e09449f30ba89f1456c75e3e984560ba875a2ff915a27c909204b8a4e3a5515b8f98c8e44be7729644ee7088937d2fddf9e6ec83927cf4b2b961a2d5024c4d602487df3e38cc1024c4d602480e73e3a2e9024c7de115a50a024875a1d786fe0398c8e2ca8fa69644b2b86280e78f980e61e847df0ba84d62e8a16a3e387de27ee3e627cc0aa13347df23088b623182ea58d89e627c87de5cd813235a40e7039875e86082ea13584ce3308f2235a8b2a0a3409302482ea135875e2fda18227e8f8e9988cc2841812e35c49fb1d7a18229282ea13589fa094a1ae1338b292fdc7a22fd4ce32ee91c52fdc0921d7a1752caccc20a1a19127ed63e2fd88b62308841094cce2094a3468dd89faa0540933e980911bfe5460ad82020cf4093115845a11082ea135875a1d7912e9648f8e8ba8cc22c38662941832a19186523b9833e982a50a22d914a02486fe2ca83ca0df90570e09b3d2cacb2a0e49d3e7529c1a4159ced2cad8aa6c09ada4159aa51bfd11a1bf8b2944bc4561d6a771446de627ce83ca9429d41445deaa7eb83ca767510f4329f65442cc8a32194cd441ce329eb4a5f2c98a5d0ead456904a0ee0ea5103110906943ec03a0078135436ca4ea3150d70df9cde433c3d273050cb43283d20f29d75432dcf60f89e91424c06a9ba4c139558c111a5cfa29da429f1a58ae6395a232891829e48050736b38dd1271cf722714fc70a3807a8f1486b21a8b711ccc73216f46e348d924e48892421b892753eccfb20c84ba73cfa25d2dacb6a41c47e32ce87e1170e706170494714e8ba519bc66e2514cff3d88cfd310c6423104f5f14f8fc5074cf5e0744ff337e90912f7c2ea2f74a5b0bb8a59072c60a0724f6f38d8f863cb9ac625d8ff1096cf6e09647b727d87b51d9ce6e1d94a7b29d8a79167c65a9a842472a4859207d8246092806a03c859e8fc50c700090c60f083d267b50c767583c669050c30d49b1d42ec0c601245bb2fa85b942dc36a70450b396c93911a1c68642c9cee0f89e6542cc3ca0f49d45424c6424e8508f423949a1969479423c66619894691b7c6de848508b422990a64c83de646508b42283d60f899ed422da420f699d5421de3a0009a420f3991941dd8da658a44268d49ff212884289789fe1e64ef765099323bf99192acd6163bd8ab27034ef73bd8efe702507335d8dfd41bc1ce06d804941ae5362c5906a2f5836a0e49cc941acbd694d9ae60d99ad5416d06a41b905a6b7506f0f683de6ba506b6dd9afe0f59bb1416c3e26d9504f1828f49412de0e75d834e)))) (q (q (q (ReplayFast.packedGroup 6 0xfb826e51a869e1bd9e350fbcae22f143cf2b880020c883f2139998209883ce8688ede01ea2d63f5a0a2411853273a43cf09883f2496949651aa09638c86ee52782068e68c790c8c4ae12c94950a6cfa20a682e201b8f1e1958cc222d92be44c8fa63a09e3e87f8d6e34f83cd0b8c06e181829a0c882e23f895161d8855a3f58a9e3c583e6961863215343cf4b083ce7b843e70b88e0e8f78cbe3c5a09d0f3c3ca74943233e5806e3f895160a683221d8833f156854e0a282863f58e0e18c89110c8c06e0a68da63e58faa1d5833e29f860278f80ca134a5120c8a25d0cfcfaa34d432302a87150b8cf222318cc10a6c06e73a40f72c3a0f294140e74c993e5032d5522c340c79278f76384406f3e8806d02cdb2e6c683d26c340939e080c501bc06e138408724387be80f848101bc08624384d61d6806e039809202c8f9a18694e22468922533895652d40b302c84d61d68086243806e03987be032928617240cb249927217240b31d6808601b84d602c40931d68086243806e03984d602487be032929217240cb0248eee1d6808601b84d632180c9039c16691c82b62a6a2ad032e77216581661ef85ca0bca7124928d1a79440b30a48fea4a482e2172841d024c06e021890e1d680f501bcfa602184d61d7806e964a8be1af833e4fe940e24d940901bc75e02c806e02c80ca3efa066021890e02484d61d6875e2c3a50a13f8c862ce8b3e2eb8bc2039829a1ef84821f588e10a6c07e2ba8ade1e1961a919826e57740e781da409032c4d61d6902687f40b33e380b2021890e02484d60fc875a1d7804e0a68976156818a15383ce87f8b0e03980ca6a381ce321832a9898e9a39d83e6113844a33a99220c88e5e1efa55a1e68ade2a288c90f9d08607c81490f3c75e02e829b01380b202484d61d78e863a08e6e1958299032cd56032844e0f386850a6d06a87f8b0e321a6260fb81f31e6a25d05bc1be4248ade1e440e787f8b0e9418c86198871d02cc0b205b875e1358cc2346833e0398ade024875a293822644ca2b63158c5231384a2a1a8e5105bc0b21d78f1e02ec1be15640b313587de02c80e602484d61d6875e9d78f8e5a1914a3158c4e128865289f816d02cc4d687f808624380921d6875e04a8f8e346a2ea3308b0e2b78662941826e919a78622a812e230883641ba53634f9372119a4d234440873e3808607c8bb62d1a50a02e80b202484d61d68cc21728fa696488b620d898507cc75a07c80861358f8e32e8c4e194809246e84a294280b21d7a86a3e9816d07cc0861358c563e38cb905bcd1a33085ca9648b0e941866210240bb07c808603980b202484d61d68f8e3468cc25a185ca85b812e22d88c204c84a23a6816e97680ba21141f302184d63158f8e45240e713580e684c40b31d7909202180b202484d61d681f23308ade17d81be1e441f31d689de1cf40b325a8ce2090408702c875e01b80b207c80921d6875e3d680863e982e601f8d3a13584a60a683e5158c79a03a43ef684836665c43e73efa1fe2c383ee35f91a241783e50fbe0662ff89d68cc80723f043e70bd83e60fb8396198a50693586b90a6cfbe0b984d612985ca04ba08a87f8b0e01f84fe2cf829a1589f9e7d38d7e19885d246ba50603f85ea19f9459158cade0b985ca0bd878a19885c29418786919839614b83e641880fe19f85b2516429b81984fe2cf8b3a15b807e3ef82e61728b0e135a1fe822812e2b7887e12985da1708786112961a919852e1589f4671492e20a645630d99e0e7759c32158829b0a695111e2df3e0d99df91e1cade0b985ca1aea506794852e147802e38146bb349a465176c2f67e79fce35f9fda19891a2a1ca5064179cbe0f9852e61e40871d680b23ef82e613585da3ef84d61d79576021910a1ae40870b982da165808601c8c25176c5ca1768c861aee1fe186cb0240f45db3e98b0d16cc5d24b8456b0ed8b3a2d6878507cc1f202c406f3d7806e15c8bae089e8ca1e241f307c8fa60b9a59201f82d907cc1f21d78f5e06f855107cc75e14c852e07c82427bda6a61e241f307c855e14b82e61d6807e13f8d3a2cfa5929b68aca91a851d07cc0921d6875e07c85324fb80921d7875a81d807e15c8bae47341f316c93ed02cc1f23e38fa602c844a113809213583f21d6875e9dc82260b88b0e321832203e80ca01a80ea15aa625032c0ca7518352778456b291883a39d9a8269f87990c8c7021028bd61989d460c89cdd089c0b20bb875e0c99092293833e35841f33e980b211282ee1d6875e089a77296484ce07ca3b911ae7aa2a8436327b89e626390b9031c9da27880c50cfe18213343230d89aee6c09aa60a6856a2f6809e0c890ae1ae4327424a3c5089c44a8f1909244b40cb0d9837e7378d2e73840b33e986fe024875a1d780b208980ca44b81031a1814a03e883a2978b160d990d5032c75e1d680921bf80b208982520c4829a1a1908691e90920cf80ca0f483e26419cc215a832604083661768a5d0f3c366) (ReplayFast.packedGroup 6 0xfa8fa24ea8cd612c83ba562858693d43eb4ec938600d93ae02486064a08772176938e12986620e699569e543bb00d93ae4e386620fa938500dd3b20ee93922b880364df809211f8f96179938e1a985b23ef88fa13587524e19e227a545b33e585e62b885da1dc84d63ef9e221eb8cae16c447f0ee939211f969a4e344b705d951a2fb447f18483ba4e48ae20248f8e3ef88fa138a8f638d86062fc44176ae93a50eec0364df82c641f93a5049c20668398a64e1825a4e340372b882622bfa09607383ba04b812600d8ede4e343bb4ec82626a2818682581ce38d907e4e992123c48dee4e7813a21d93aa3e1a43e3cb4127098a0964848e3219a93b2024907e4e99a8a0618a122a981ce38d8ae22bf812e042803681087f2081a4f67849389029c6660298092049938a1a095c248190be10b9381049cb023bb87021058fae07f80a60b1937e6839386629938e081a042398921204984ae0e683ba78c80024e78dca8958f7604c9e7a4b49399105c0a60b1937e6839386629938e08180920498b5d0eec2c6029937e0819fe619aa04204e9a0e4e198a64e38ec6024839a16d424317b810a42482420e8c0a201240a763182c62c0a69e32d93be57091f64768ec61c080928eea32602984ce91893cd087c66a34e9421024cf5a08780923dc8f6653e85be64d865a51c4093024925a0878de612d8f5a3998e365308b963cba2a24fd8cae32694863c0a26610e80fa42c823a9869bd22598daa36e8d8a3aa8eae6f59b6a6f689da0d78f422429b224059bc1087c092845821d024c6060b78ae26ae83a23d68fbe6398e3664d87fa3db93d20218cb225da0ba8a88be2062855a2fc847e3288c2e3c28a8e073a17a54c88961d080fa2fa804a1b480910b7daba0b783a23d685be0ee969281e80c90eedaba0e88ebe0b785ea3bca42a0ee925217485be30c8f5a3b2830e18187728f58baa3ab804e27a833638f84fe73283ca105a25e3ed9dad17ac6066ae83a23af925203387ee03e82de3d687721358eca17a83ba174830e6c586c29aa8b5117acf5a1da9aba16f83a285e86c603245e75dba4a202143a33d6a3a69e7860e0b783a2535a3d50e8c1be0e843bb5168f6251843a31838a4e9ae41db0e883ba4ab81da3d8a79e4a841db0ee81da0728185076d2ae0ee81da0e88ae61de897e1e08aa628485e6493825e3b48a6644a911247d899e88c81928419241179c5e649783ba0e88a124ab81da25f877e5a692a28e2926649045e707682c60e843bb07683a20b09215076c1da485a69e48841db07685ea49741db48881da4a885f690d9215076c1da49392224ab83a285e924225f877e3d8a4364858a220ee41db48883a285e924217992762b9920a25f877e65188d2161a1464ab92164a8926a0768e562888f624488e19179d222098920a179925e91c92364ab867e48598ae8d381ba06b8f7519fc3a285e924225f877e28881e217d92a22b98e561ab8f6247aa35517dc3a2288a17a490897e1df88d249392ae0ee8f6a777929517ac2ca0e845e748883a29a782ca48543a3482877a4a285e64978aca28f85ea4a583a2488a7ae41fa39638c8f564a88f5a19a92ae2438ec617d9276250926a320888e43a90f282c91e28d58b1a63b86e10e8d28a0e8907e4a843a317a92964a285e64978aca3de92ae3b1868e0e8927617d890e3d543a34a28aca3d592ae17a9296179925e4a2920a1de897e1e0890e250926a2ae8c8222190ea82c8af25708b1a49392420e8923517dc77e1e08cd28a788d917ae1164a245e76ae9289102c5e636d8409134cb125af446726086aa43143072eb83050c7c31e82289d214e854627a8eb50efd94a6538aa10cfd94a0f599f90ced70619896ad021c60602142e30cf833a0b8821623f9add0cfc33e0ef821672443bf85883be6d0433f71f82166ba433b0f583ca72242e371e83c271d40870ce89760cf8cc258f8ae20b88bba01f8d82021a0962a48465021c5da0b8833a0cf8cc225d963e2ee9ca62dc85ea98594522b882860218afa50b87be1349a31021c5da0b8833a0cf8cc225d963e2ee8d820a19ca62dc8c528ca807e17aa6165148ae22a88c528c3a2c602184d268b42e317a85da514833e3308ae20ce95163f887723c582e23f5a49517ac5da0cf8cc22b8833a1d6897658f8f32a0d8d81176c76201b87690cfc5b201b954a16c8f9601b833a1d8a50a5458fe20cf45b30ce87ca1dc44d31348e0e67983c266a44d300083c2678433b38d8bb23308cc63158c52313833a01e82860a2a2827718fa2102a2d61dc89f66278eb90cecbb20ce8cc5119ca868b5435703280110cecc4a3158cc208c8fa26ae89b61dc989e1358dba3cfa50a8b9833a4d7a2d2931841e2819ef60d5441f6ae8eba6ca89e20d5c0fa810835696484176e4837e0e08b510d5c0fa964835626193722c1841650d440b27489ea1d380023ae83c20f28dae94299090f3dcda46e43230c883f213983ce5658fae79343cf12d83ce0c883f213993c6)) (q (ReplayFast.packedGroup 6 0x23ce3664d8d0682e855643ea059018cf5a18a84d60338dae36384f217a845211789864dc867e0239ac26be9aa66b698764628b8a1aa8c462129af21968062065c43a8c6408f261810673f9c221aa808e212865a42c410780e836a71c9cc270480960419876076818603f8196463467f1828d5d17add726bb86aa65a884a22044f3111844213c40cf3d6862a135857e113844617a9d366bb8c32220860a03380fd15fc4d61a18c7e0c4860a1188dce30c80fe42c866615f462b1358dba3688dc637298e217a8cde2978c7e0da85f60c48452433825d17dc71237945eb1358446110825e4dc84f20e58efa1c4a09113cc4f275c45c73718dba24391020c9402b13f8022171860a17a802a2438507141832517ac60a0088db61a1850705ba5ad00ac5c6182a28629389b63d2802a95680760668c9e401402b00884fe171860a75390da1568e268a19d7e26d84d674e85e6141802a1069b31179ca4e30ca5be21045c700884fe13789b601380fa2918c32179991217d890e171a2e617a8841171e28615680fa291a80e13585c639b96be207807638545f717984fe0089d3e37285f5179c4fe17d8dca17945f703e8c3200884fe13789b601385f6183c0fa17ec95a2e945f720d85eb03e8c32291807603a80321aa8dce1138d0278e8f021e645e703e8c3229189b60138d9e3a28e7a15582f2171881e01da86e40180ea28280aa262a6fe2fe8419171c0fa30c8835137c04e16f9d320f3991a75b860a3678db63708e7a3a881f27579d662439aea0a084421158856094890621488d625741df1379f7672b81de7e5459750282c64ed44f3734836a6bb43cf16f9d5a3729d6d0c9c68636e9f3674f83ca79742b33f29115008c5c600841d7421879a24ea18d066cdce3ab8e266b3402313f84f20089d7e135803e3cf832601e828606f906e075828a8f1a30e4018ba681196be0aca8de0aa84522788a02052966a2138cde3728dc21bf8842066879d0c9c4f243e9b32919832616583cd0c9c4f200f90fa6cc855a1528df69198a7629c8a6e6b3a6da0138022135832631ba4d65af8b723c08452424a3263078bfa1f688b10c9c4d60c996bd13cc02205b84fe13585e604b813292f859606d904200c82ea897814a4c284f24c345e705b936e13596bd05bc4fe05b45b33718dca3ab458b04b90425af402300882ee1108c563638dae36d87caa0d840b8b98f022fe8d75008cdae36d802206fa875008c04e162802275f823243ea50a36e8db613587ca9e28d7610285b20a29b320f396bd16ccc4e43e8e0e3f5826e6cc40233638dae36d84d64db8c9e32a85ae3c087ca3d2a2e635d89e22fe8456114802116bca4e413458b36e8dae36d9d7e1358b460b98b628a18cc64db88c206f88364968732253930a13cc5ce4ae44b77cb9f460f89d35128c68604496be0ad8e7202088ca92aa06111fc79e001441714d828d0f3c6e693543bb13593f5001c0fa42c80050e5dd9a739836a6c243678a2845e8d3432ba1a84a102cd14e363844e297832a0e0835202c432b097832a0da8c7e6ba432b73083d20a0430f0d983926b5428388783820d49b19097dcde764836a6bf41e77bc876d066c0fe17585ce4fb413f29ea221049c2be03fd3b203f81264e480364eb813e198938e1b283e904fc1264e480fe00d93ae04f8c864ea819a3e89691066c0364eb81264e4813e324939a03f83f2484819a4df9052172419b00d93ae049939204f8c864ea938e06691f642980fe1358c723b180921a9825e18a83963e88cf9066c1264e4809203fa2321a5938904fc1264e4809203f813e475a0b2066938e88c938a1b485fa176419b04f819a4e780fe0499392475a0b200d93ae3b1809241ea8e24e29b8e4df419b04f91d682c80fe04993921b280364eb8ec6024921226a93aa0ca8f464e2413f00d93ae3b180929d38f0e3c181e64e9412702480364eb80a64e9a1164ea819a4e281264df868e04f8ec61998c8626d81862ada7f6475a0b23d38cce3349a1a4e741e72ad8281066c0364eb95c247f91a604f80a64e9a1164ea8aca066939e3348f562439359066caca2508f5504fc09200d93ae02993a684593aa2b28ec603f939a2ae8c8204fa4666a3807a0619a221b7938a39595c243d91f64e78d6669b939504fc0364eb938e19780364eb809202993a684593aa4e6813e2b2a43a4e79a6e4e591e24698f562438c827ca8d7e300938103fc0fe4e480364eb93b202993a684593aa9b4938633586661398c867b883ce7b740ff10580364eb8b024ec938603f938e19881d206693a903fc0fea4080fe4ec809200d93ae4e183ba4df86b62ab83ea1d486c64e2a1aa07991f647e8c1a42089b60618a1226d81864ec8e564e193820c3858a13c8e3a82a43eb18185d903fd3b202480364eb8ec64e183ba4df8aae01b8fa24ea8cd612ca10e12d91fe48091a603f958a16ba172243a4f62ff93962919b26988a0150eed3b2024938600d93ae484a17a4e2957a47d91fe41791a6) (ReplayFast.packedGroup 6 0xd49db9001c3ca135812a11588568f9821a36e890621490b20019b5a6ab88d6522412b10880fa2e9895a0ad8dcd035c2f613582ee113844a110812a36b8dba3158f0207290b203e80060359372235948a9d0a6820e18cc5072ca460c5412b110844611383e20bd84d6638812a0f38dcd04acc323a490b203e9c022ac9c0a824904902bc2f604a83ca06582ee113844202b81ca3738bd630c80f9072c2ee36b8c5610287c9065c2f60c986862438dae0ad9056446416f041802a02c82fa023a1160bd8022135860a072825e40b83ca05b83261a18dae36386aa4469e6a1798196796416f0088106182802a0bd84d60bb844616b83a631584b60d982ad041c0b200a82f60088db63708106182816d041cdca02c802a013802207c810502cc3ba023e11600a802202c808e3e19412505940a033c2ca029408f023860a033902d023c4a20bd808e03385be337849316f8d2a36b8d8e7ee8ad22f48b860ad8c0a6ef916a015a715023c3f234a844a110808e36b80ce16f9c6a2b488ba781408f1138446110844a12884d634a98e2124808e7e69fb67ee9c6a2019e05128c2f613583f234a8dba37198e21248cde111844a110808e7ed9c6a2b49e062e48c59023c3e202386667f286825a9449303385bd02ce11600a82f6013802202c8dba3718dca09784921a19086297816a0d483ca0f8821a1409db9124c0b20978dca3718dba845802a0bd804e00882ee02b816a0f3c60e08640af3728dc636e80ae171425f243802a0bd8022182850617140b300a82fa84582f600880b21829d7e0978db6370816f1a1844205ba5ae41a425f072860a0bd84d640b83ca0f8825e1a19e6e0c98dae36386aa4469e6a1799e5a124a319097c60a40b866619682ee16b83a631597c65f58f727d540b300a82f6013802204183e207c825e02c83ce37382ce1118442412871213a42cf0f883ca0bd868678e9b560b3834e76e43cf0f28dae0f3841a1c48422114900e6d144231089db60d39b51108c3820d49b0d106dea60e09b5d0f3c446110870e0f39e0a0d39bc90f3c382430425f0f883ca03e8c320ad825d0c5ceaa9338d750adcba62308835097cdce11384627ab87127a441f30f88db6370821a03ea3e6291825e0d49de265c8e7a07c425f03e9f4e6a18e7a20d84f620b421b0f8821a11084220e083526cb421b0f883ca0bd8a5e0e09b55041e11600a82f6013802204a816a36d8dc20418e7a370802a01383f234a80fa8f987ee20da86a13d907620b412b40b8dc204aa3e6323416b16f8d2a1d3816a03e87ee30c8ad20fca86a8f98a2e71a416b0bda1fa6ef82ce086410705a84422378382297402b8458029023d6d2199971500ac4d600a808e3708dae638884e04184fe75b410700a80e9023c02a008808e03ac3ba033c65a199941238d8f8684e93f1023c4fe0ee85be0fc8d2a74c83ce7579d6e3a28d9e36d9d6a7599d622df8bd230f874a30291663ee913633b88d670784561179cce75486820c5402b13584fe00a81be073808e0338dae04180320ba80ea0e589c24964107013802a0a180ce135808e36b81be07381b604189d20a28e0e278825e341a30e3b0425f1628cc5041c10627a8f02066cc4e0a28fd5041ceba1508ea9033c08e00a81be00884fe13784d663881063718c3203e819a0bb84460339d3617d9d4d066d8e21358cde17d857d033c02a1498542073802213f84de023810630c89b6a078c1e37180ce2b78aea232a37221a40cf00884fe137802a023810606f8c3203e8dc663881b60738f3e012811233780ce15f4107041862a02c8dcd041c1ce06f80fa03a8a4600c80ae1508eaa3969ace17e8dcd02bc0fa17e8199023c02a07381be00884fe13789b601384d63728db6370808e03ea5da03a8a4669e803202b88429149306041868611184a1041c0ae02a80323e18dc236d8dca36784d63a28e7a1e68bfa262993a3bd9926630841a23597be1969801023c4d606f8db637081063e18dca36781b607384de0fc867e1a38bd20239ae66bf8c7e3a2852630f8b7a0bb844a11084f26c19ae26489aa66b58efe37a8576235809e4d58fb1023c4d606f8db6370810613785ea0da85260238061041ca5e0bb844638c96bd023cdb613582ea11084520c4864638c82ad018cdb63708062372868e367867e0979c120f488d67308446023406311284561a5402b00884fe13789b600a80620ad8db63708106112845631f8697297825e0da90cd041cdc236d81066a989f2708844242d410718a8db6370868e02c867e0fc8d2a23581066b99afe6be8e8a30f8b7a2f49b0633b8efe463918a45b91523018c961fb87fe21fa31e6bc410702c810617a860a023468f1bf8442261467f4dc9d9e11083d274145eb4be84421a1408f02c84d602396bd041c44611486861bf8a5e4dc860a04142b76c29c82753860a08580fd023e4ca0ad895e2808d31018c4fe00a802213789b61358f5a02385f601840b31168d9602c40cf00884fe13787121358de5))) (q (q (ReplayFast.packedGroup 6 0x205415f4969a0e08198a600ba0428e78aca9eb815e3d5807a0128a3e3988649075d17a02c8aca28f8b122438ac2522949e41f949a25594821f3936e525982a437897a285a38a512a1b603f92ce4fd41bb9b396bd047cae204781ba620946906ec11e41f94922848aa625e8ae24968612059944a06d93c68d3810a08a41b75278ed202c869a39591ee243a2322b9829e09a9489059d8c6047c0fe2b8907e52481665258f860b093c6098828e04798e1059d07e5248aa606d80fe286949251a925a52780b23b482c24f18ffe007802e059866a51286ee395904247b812e00641b703f8a1a2b8925a41fa1a206d9492064913e4508aa682c8c1a45189a25258e0284ea00a6878f5a527944a0b091de4f194221b98ffd06dc26e41fa1a206d94963e1811e5db41b7868807a41f8ede02c949203f8a1a496a4ee57e94865af8fe604b88662bf8dee0c68f75047cae232b8fc601ea30e43e8ca602c94921cd948602c949e49680620a88dba50899228fe948900ec13a522944a52780b250886ae3398e563d491fe41982764fd402f007946a098925a683820652780b21a894220aa8ed204e802e3dd948a0e685b612a93f500bc16603f81ba841401f07f803a00b82624968e1e09881b60a3949a512801e5248ade2b594860618a12075811e52241d7927a8fa09c416f03f96be059d49209881325218aaa01f80b2288807a01a828e2b8949a324816e51281665228916217877505bc2620a38ae252698a6683946a54894220e686620b88ffa7a08db60c841675278ec652481325218aaa02c8a22395816605b91ed059c66a1aba772059942105bc0b2527893210ea012508816b28393f5047d49e39580b249689168b7821e33f40af92f96bd018c04e94280ad013c06202b84fe2ce804e04483b69b9a459018c04e02b80624dba459018c04e135806289d96bd013c0ae047883e0c784d6013816e05a81d64db8aca13f807e2ca41d715ba08a097411f3e780ae01f82e6135806207f811e069d8c65af416f1b78061047c2623b640af13583f234a81a6084800605b8d9e3728db637086fe4218a5e2938f86018855e07d85fe6038e621a18eb6013987e07e8252047851a14d824e01a81d622c8d761fb8c3a0868bd22358cee463916e4268c1617880ae2c5421b44582b20f483e2741411f61f84520c48366047a65a0c241fb17b8456117a86a81d9e1d05bc06205b8f8a069416f01881a6001816e01a908613581f6870a2924c88425001c00605bc1a68008061001c00614481a5001c1a61118442113816e2b780062ce988258641df4e582ca52b41a7135a1165af816b683806104fc8de04acc7e0f883ca6d540eb3c28cc502cc0925274063845812a0018b462ce81a604f80b205a8062111844a03a811227340eb0018dc236d8e3e0208bc9018cdb63708b264218afe0018b462cf8b3638f8bca07780823a88e7a158a8160868c7e03a836a018416b05a822604a416b0018b462ce8b362788a0630a8d763aa40b304f81a604a8afe0018b762cd85be02c874e05a9a9a2788a06080a816781a55275b8cde897844e1129bbe7ee9c6a0158b2105ac5be0018b3a05a961a337416b16f9d6e0018b3e36e8bb2948816a12440b304a822602c80062cf8b4604a81a63708e3e36d8bca2bf89ee07e82020aba58614785560228fee01242af0018b362cf8b4604a81a63708e3e36d8bca07787f607e8d9e020827a1b986269c282b9077e522156818a0228ed627898d5069c4d600180b204a8bae2f0a0662d1813e08989e22808a0607e8eaa2518d9e37289ba210830234e862664886e692f847e42380fa81981de24781a652b42277f9845e810413f0d9812b04f84d65af800604a8bae2f0860a08940bb18280b904ac12a0018dae2ec8db604f84d6097e2265af416f96b832904ac0062d18b3a2cd8d7604f812a135825e0c4816e0ad82ae09ba26d097c0060b380828f18ade09742cf30a8bc9097c0062ce961a04f84d6097421b0018c2a08680e90adc3120ab828a097d8825af41f314d8286193416f0c486520ab413f46a800609789523718da236e936e04a80062cd813e023a45a2f2413f3cfa5c23b3412b001846204a813e05b81f216c825f2d18b3a2cd8d7507cc00630a8f9e373416f135800602c846204a813e05b81f22f0a68e0c78dc237283020978abe154425f81998ca1bc852e9198ade3cf825e03c82838c996bd097ca468af824a27f41f31358006111846204a813e05b8dc21bc9086164804e38f854e2f2855a18c81cb0a2a08d05bcb462ce8b3605b8dc635d8ead05bcc2a373413f0018db6a0d412b04a8a3e26b812a3e7a4fa4db800638f8c2a1188dce258a36e11184d604a8f9e28f852204f86f104ac4d6041c60a5af40d726582820e583ca10640b30018f8653040af196866651e408f22b8e4d00ae47e111a0a1008c4fe1a14007008804e00aa11602380b2041816e02b816a035800636b8c3203e82cd001c3e20f282f60018d8e1168a5e) (ReplayFast.packedGroup 6 0x4481c22278f5507ee5ae0bb801607889ee7b086e9078cade04487a611e81c22a5889e3ce9525070c63611a41b70a1a5ae2b788aa22d9fe2624862e18e9bee06d41bb391908a1e941b777184d105bc06a044a5ae0bb839e00580f703e89565af401701b862201b81ba06d801603d908a96b8e4605b886e1d59ef231981c1076cfaa18641b700581ba01b80f6044816e00781b607682da01e855601b81b600580f605b811207686da6f941db304a03692b41c33e0854906dc01606e806e03d81120078fa63e38fa218181b629390923a541b74168b0e07081b696441c3321a1fd06dc1b60dc999906ddec60de9d2103dc0f614e81b600540f701b8762005a6b67bc401701b81ba73a86061d880f61b686d64148016076a34e1b081c1076c06e06e81da1859ce9076c01601b86061d880f606e9cea01f801e04ba4be37ba43606b905202d81c301b81c207680fe08683c20fd9df9076c1da03f41c307081fa03f41c30f783c6078a6fa03f401703d826206e806e73a801e005a45618580a2133401703d806e06e9cea2e3801606e806e73aa6a6181876203d86ce41486d61b6826201f801e087827237b82aa0fe812e2788a0208983de0f481c270d9daa10a9e4608a8d9a2109a8a8d4422b01b90a21479e2a1598f8e356422701b86061d880f641483fa06e82260f09c3e1009db9089c0f601b81ba00786061d8905273a9e427728412711821f18580a206ba4bd086de660889b5507ec06e07082223f39b65070c06e07883d278b40f73e98fa207ea1fe18181ba01b9cea3e380f615185320708a7a91941c32c38c8694180ca187a5ca03f40f701b81ba73aa06601b81ba73a8fa607e8fa287f8f8e2c389b632186061d88f5a03f81862ad821a0b094fe03d943612c90aa7b181da070a5062e3852e85f9dca7ad856651640f72c3866a1b486ca03d9459086c1fa3e98f8e2c3806e06e8fa287f89b60618ab632186061d8866a3d693e608684b24ee86d21b293be03dd58e03d421b03f8b0e73a9ec67b781da07080ca2e3852e85f9dca7ad85664ef41fb3e88655078df3e0ffa589076db760889ec5075dede7e78d427eb41c315e9caa3bf83d279241bb0758afe06e806e3e38fa234681c20c78fe1075c1ba9428299070c0862318262161a09e961a3dd06ed45201b862106dc75613f8b3a586a466148a1b906bc12e41b41a73698d861fa8f29064c0021ca83c2160416f01b816e06481ae069852a1d841a701b811205b8df618b87c654d8d2230498b606941af01b816e06481ae4228e460448df62b781321e985360a3826699a879106bc06e5149be5064c16e01b9cea0a6808614da4bd05bc2f201b816e0218192545829a3f8826282785ca37e875606d419305b8c560218ade01b9fe2145819206b41b71b386d694841af1d8862e0eba52105bc60605b41a743e851d064c526919828e5868b5a09941832b8872d05bc06e73a887201b9cea304961a2d6a66a948416b94d837e0c341678d08965057c5fe40d415732b8085047c2ca53d40c72bd8181030c06241c40bf136806213b40b33d6993500ec60aa12a6a6156402f3138ee9009c0c202fa8d697c401f0b982ee73a401b2b2860a06f9bea8eea2862a7909233c400702c949e001801a4f181d62b29486811815641f89b6525944a52681861038c8239586b23b1a1aa25e91f6359948269b948a43f82966dc401b001a116055917a02c949e51280069eb925a38c866a006907e526a35647d8c1a43b92023b18aca28f8b1224380fe0788e562c082920b4901284594960648aee49581da25e89922868ab6449899e268801e5228a261f49482382895631d88622249485007da6e2b08239006d44a001a7ae01ea11652580b2527925a8d381ae04e862650884ba4fd4007001802e007400749696be006818606e9bc60578026070974e28d830a2a187b2230824613f9d160c484ee00184d9006c1665248a122a9897a5af93c6527944a0478e561ac81b6526946a33f81a6525a6e6006401f9a7944a02c949e496816e00e816a1b9946a007a23241091f647689b6061811e526a482031416b05b803a51294221bb816a526811e228818505ad49e03f80b205a40c704b948500ed25a9dc8d3a0318039069e1165af917a512949e4f186b28459492395897a0478aa6284949a06d8cfe51a826e06f94920a38a722b79486245843a522998e6fea5fe8c2416705581fa84581a5055c9b606181fa059949a52593c602c949e3b18ab6055948a318949228f8aca0758b12521890e8e341574f181a62b281d669b815507ed49e098802e6299f32845907e51a942252581d2526415f820974e009a02500bd8a600b41575219496520892e5278aba32081565228cd22db87ce46694921c98239055d482525815e06993c65218c82527892e02c8aca28f89b60618d6643891f64749422055828e09b830a266a29638089ca9028bfe21e4157285949e3b180b24968192447934e380885a07f81ce90281562ffa322)) (q (ReplayFast.packedGroup 6 0x73a808e7df84fa7e79d620dc80c65038e9200840c734a8d4a4bb80167ed404b07281aa012806a73a811204d936e0318f91012dd620729ede01280aa77e83460799c620389232078404b07981aa01a81ca73a85de7e7821e01280ed087c95a96b404b007806a7b79d620dd9cea044804a05f821235c9cb6017a7fe017a63a40841f31409f3d079c1ca73a801e96b81e6133a25d079dc620729ede7e38cce7589cea96ba74223580aa77e834650041ab01a81ca7b79c6233381aa7e388d635394de80f89069d084821f98a4203b41ab06a9d620729ede77e83467189cea02381e37439f7d06ac1ca7b79d6233381aa7e781d60dd940d06bc1ae02f41cb02f81b701b9aba3e441af01b88ee3e4419b3d68b1e16f409b0d6809a1019641060c53a72d41730e383727e7a08a758416f14f853a4b29fb1030c7227d9403f0058771009cbb2009803e05b80c232f416f00f8f263c68f1e1518ca222d89b203d961a62481e607c86e62af40f75458fe23f5403f00985460608cc28ad95163f888aa3138f81009c5462ec80f605b802622d803e0608cc6545819900fc03e03d8c9a3a3403f00988b600f40272ec854603d816e01e817209180263c683b1009c1720bb85461508e2a4af80267f58b622ec8cc64db87321dc87a905ccbb215180f605b8172545819a15195162ec80f605b8b7237c81a701e83b23f588c6331417301e811290f818105bc98a3f882ee3158b7103dce36009823222d85ba4db85460609fd630785421dc80f5009c5462ec8f1e06095163f8819a33181722d5816e39b8e8606b8b562d3802606941731518f1e0608fe25458da62ec8cc622a8f8237c8b7200ca25205ca25d05bcdb22d582321d9816d060c2ee6248c562ec81b633188b622a88c6060961a0a180163a2876605b8e42674800505bcb4e05b81ad060c182342a3e1060d61a5a482860bb9322390416f0cb81a5030cae20308a922a18c4e328a2d601a8262021907e0a040c32b8828e31380c232880863158c9a50b8fd60c784ee3f8410765283ca69840c33288c4e030810601f8af62b88b12274a2d5041c1062b88c4a31480c25878ca2326a3068174107328808631580be4af40c30308c523288086312a37a3158c9a2ce84fe1ef84ee4af40c3030807e3288c4e02193222b881062a4a2d5041c31e38340c33288c9a3138c520218c564c884822b880c2041828605b8f81041cc4e2b881063d6a1ed041c0c23288c9a3138c522ce808631593220c684822d68ae20228f1e04183e605bcb660f28001041c55a155826209b851e17b96bd030cca23268c4e31480864c8831a1208b5a16f9f9a68b8f1e2268f82155855a17c851d022dd8e7e683ca7a7404f2c186fd008c08a05b9cea391908a008804e3788fa205b9cea391908a0088106013c1123078c2a01380c21c698ca0a181c9041e11605b802273a81120228dd6556a52a2d2a262041402305b9cea044908a391808a156802202e807a3758f9e3e8a3c60a1955a94a84722d281e289892de1709d167af8a6905bc22a02e8fa202f416716994f9030cc3230a804e3a98acd02ec0223ab408b022822a16c408b08e9cea391908a044808e2f2808a28f8a4602e8dd23a8855a01e82860a2a8f205b864215340bb0448b4a94a8d0a09b8d0e1c68165022c23a73a808e2f281124228e46007808a01e82860a281368d0a046801825605b87b63b8871a0309ace18e8eb63e88e322cb96be08b849d022dcea02e90fa155823a023855a0448226060a5ae632855a1828606416a1165af9fee9298089060c55a155811217c821d02ec55a155818273a908a3918ade2278ff22a8863e02e423b08e804d091c2e64f4423b20a98c9013c022013822b18180bd089c58e18b821f1478b5a0ed404f822804e73a802208780bb84581120ed8b5a15580ba18185f25af851e92f90f9087e08a013855673a8c1e30a8112007802239f8e9e30c862e18180ba37f8b7229683a637681ba20aa5ae416808b42c9c9aa08404f8229cea3078c2a044871a4228e46007802239f804d008cc1e30a8976822855a0088e763708e4673a908a044871a013c2860a28f8205b8c6a2da8b71008c02228ca069008c432822855a0089cea422811201382860a2a20a05b404f822802273a8c1e30a81121c6908a10c855a25d856a15385162dc8c6a3e0402330ca08a156808a10c818a3078c2a0138dc6008854e08794565488cea0a28f823108435087c55a06f8cde01383363cba78a03e814a494402301384321568976398a3628a48eb227489da0a1828a153a20a14383aa2dc8cde00886fe354a2d22c18796088a2ce04f408b022a81d05ac16a94d821e4f59ae5087c3824be421b39c98fd07ec06a04283a106dcbb23158cb903dcf5a2139596378a50a4b740c796b80c6005a4be03d40c700580be031416f8188469031c06a044828696b82ee005816e06d80c607e908a06e847637b821a5af41fb151a6a6005816e06d828696b81fa25580f9086cade) (ReplayFast.packedGroup 6 0x1c8ada22d812e04c993e01d8f1601f855a13b80f501fc60a08a80f602b407764fa79a01d822a4bb9fd64af800e5af873a2c1900a4cd8f1101dd93e02f9fd64af874638a407332b806702f9ce9000c106000405f2a1932a0ef405b194a0a21b286c614da8a9015c6929fc8169002dfd67f8805a015800a021a5ae8f18a8201e805e2ec855618ba11601991867fb40671658005017dfd67f8800a3158cc68f1807a868405b7f59fe2315800a2e88cc684e802686840577f58c560bb800a0158ba22fa80e9015dfd65cc8cca0028dde96b808e0159c6a6ef9f867ea9fba13e9ee9015c00a7f58cca377a5ae5cc8d2a31c80567bf8dbe74a9f160179b7a2e780666658bd2016405f7f58cca64b8d2a31c9efe36f99fa74a9f162e780661408bd26de8382016c80e93040570f59d826c29d9a76984fa70a400b0029fd67f888c622d88aa8968caa3279fd60bb992e4db807218d80563428c2216e8b31002dfd67f888aa23188b6230a25a32a8c9e01681324f4826e0fc9fd60bb811221f8d2a3908d0a16e805e01d800a7e69d6e6ef9f867ee870678140777bf9b7a74a9f0277387067c5400b0f59b0a75e9da6739870a00240730cf874d017c2ee07084760d8405b7f59fe20bb88c622d88aa32a8c9e4f48a8216e805709b8e41014e0fa896808a36b899620487fe6f7404b012a116016404b0169aba0129f660158005012c0520169aba0018b02048804a7eb807201786f501cc05a6ae80062c081220129fae017804a7eb9a42692805a2b2826e31780526ae8a3e3478d161be8e6a166805a6ae80061398675014c05a6ae80062c0812228f8aca014804a7eb9a4269282928e582623d58c5e0159f664279c628108206080834277e80723478d161bb88ea2f386360509e8101cc04a7eb805f11884ca7b74053016805e01c8d2a016804a7eb84c2001807e076a78a0148d927e740730168b02048805a131805f7b79aba02f405b3e480160129fae3e480060159f66016848e718848677e809e11886767b783f23a78e8a7e79fb20d78b7e13290d1016c006016880a7b7405b0129fae3e4800601591567d940571c880be7b740530dd838e0d79bb277e8b8e758404b016804a0159edd012c0520128cce8228dd5015c0527e38d4e015940d016c05e02f405301d80726ec81ca7b7890e015808216f80964fd940a1c882c60b29f664ed80fe8d38e4a405818677e8a122a995fa0269142014805a812409719d93f5020c0726ec80827cf822200680fd020c0726ec804a00680fe085818101dc0560059fb6024941501cc1ca7b7804a33380761c0a6a67e781d601c9c6201f8b8e3369df901fc0168e98f9101cccce012807601c82e607e810a185a19e85ba59a9f486da0e74077012807215c8bc281981ca7df805601293f619d816e45f405f015804a01b8fbe7ed82de50540570729ede01581726ec40570129ede0158b8e77e835e017405701280767cf853e7ec821208d9cb6015a45a819887ea1c9f7d015c0767cf823e012807ea1b9ede0158cce6909a4a0209f9e0d79dfa02a9986125a629020e08a01240770129ede0e2805d015c04a0159bb2038807e0e3835a7e79dfa02da66207f8bdd015c04a06b9ede04282e607e8056017e08a7e7405701ca5da07a80a203c8a4a6909a4a0e2835e7cf9dfa405a62a927820e1f5a599012dd62012805e01580766ec80a26909a4a1779f9e0d4837e07c9df901dc3820dc834e01d4057012805673a9ede007805e020846e11d9dfa7d987220259bb20318009025c0a207ea5ae01aa49e133a5c224fa2f5020dd62012805e0209f7e019810a73a9ede6909a4a9f1a0363eda5fe09e98a68d090968c3a5ae77e901e0269bb1015c056017804a06d84e68138f924db895283a405775881ae6ec8056017804a0fc845677ea61240c901a03b808322b80828c3405f0259bb206b8cce01280966ec805e04d9f8e7b79cea35380d2a00981a77e84060669fb64fa801611d80c24fd413775881ae7b79cea0dd83467e7981a77e405f0129d627cf805e0db837e0d280777b79f9e8349df9017c04a0259bb27cf80a2758813672da28601781aa05f819e2e682fe7ec8b9e7df883295680768bf89a629881ea092419f0259bb20129d6272d805e408900297281fa0679cb505fc1aa758813672d805e01280966ec80a27e38cce7e79fea2e18bd29ff902240a855a400913a30387ee1ff9f7e01d8bbe1f0a2fe2988992084817e06841ab0259bb206b9ce9062c97606281f904dc04a0259bb206f8a29025c096038c1ca7b740977e39d6233384a6353837202580d3375940d025c04a1299cea0258fd277e409701284a60429cea75883727e38d4e0159a426928fda00288022089f7e22f825611d80c1012dd620729ede73a804a6ec83720259f8e71888d63339402240a74229c8a9a3f1409771881ca7b7804a6ec9d620dc80560259cea03882120348fde406808e03be53a7df40e30129bb203f82227cf81ca7b79c620129bb2))))) (q (q (ReplayFast.packedGroup 6 0x17c8e6203ea8eea0381fe01985620828a921058489004c00684598c603f85f20048035007c2be4874013199801201380da6d9401700180160b2a69e03f401700f801e00d804600595c248190be1a0866610b9409005c01e00d804600fa11604880160618ab600b40172b28f5600d801693e404753f8aca8458f56541805600d403f00d8f663df807e84594fd00cd41e51f8672510401f00d804600f800600782ca03380fe4aa8031007c206810813a001a14a19a9a0e098803601689c2965947250d94fe19781d2048a7c60e684ae0208b5e16d8db6536804a32494c62b7801e801405b00180368458059015c0166d3403f011803601d9446197805e03f82ca516a1162b2945e3d580565138c8200f8049017c07600d801a0179459011c0366298076011805f0339465011d8a648f807600d945a8458aca0238f560489466506890e3358b1a47f91a64d6403701b80466298036518404701c93e2021a12900dc06e542929e01c809650f805e006a34e07b94fa02694ce27194e292d815235c80364b1818e3dd4037017806e542807200694fa02694ce09b9bc60618a122a9809200d827e24a804622298f1026c05e9b9806d017d29e01b809650f950a395809201c80fe01785ce8458aca9eb8f56540a6ee01e890e2398cd612f91fe4698d7a026812e0f4821a04e8689026e1165408c8a5334097a39808e017406f542929e01c947a3b4809603f801a53ea12a392a28a8d381862a98a12026946201b98f20fc815a16884ce24594cd026c09603f801a01ca12a4a78031025d50a51e807208482be01793e2845950202594626838206096943d025c072084805e8459502542947a19e80921739915023c6e6441408b0b193e5021c01a049406301899b1020c65a0e684ae78c401300492ed01fc0120a94077004944901cc012526406f00486ed008c8c2013a06673a801e04388ae008826e2d28dd63a08dd9007e06601b88c222b80222ef804e0088df20079cea04481ba1c69ace3078dd501bc012230806e81980be422406f22988be2a880670049321018c062624405f0048165013c01202f404300483ed00dc03652e403f3308ade1ee8f5500dc03e00d907e52b40370108b0200d403f01094b6013803e016cb022b28f5628fa22204880173218666005804900bcc86199802d015c8b601f40530b280fd00fc04200f94b5013c0428458035010c012520403f03394ad00dc1de52b82c603393ca9fb94b500cc1fe8d381be090402f0cc95c1005cdb21ee40070048005003c0125af400b002800d004c0161819b4e004400f003802e00d9d6d00bc042294400f00380427c44003000805e2a84013004802e00f805213840133e887723e8802e88a80120218fa23278dba36b803200b815601d9282964894e0b780e653f40338b980fa291817a210803289e40133e880123e8802e88a804e3898e3e01d93d24a0a3d2015908640e8066016a591019c26e03e8ba68978baa2b780323cd405b1a1814a04aa6aa0e48b25015cfa200ba22a01d93d209b92828f482ee515a3ee04494323198146176862e15281ce0a28f828f189ea9b2a3d605d80fa0d840531b285d9013ceae36b80b900dc3da012402f00da50a181803e00d9fe200d808601b804e04c812e22d88c2016806600b806236b805601c884a01480820ba80d64c44083021a4be4f4808101ce25e28a803237b405701b835500bc06e0138036021805a000a62e138a8f6181808604c88aa4f48ade1e4802e3e0404f00d8086016807218185da01980564a7804e4f4808203784e21b681c5020c06e181a8360218c9e1f28f4a97789d2069407318185da01b80862b7855a152828e22d8132a248792a3d8e6216a84e2046a3d636b841d019c60201940570138f6216f866251f404f16f8036021805a01b93d22b7833a01386624cc843e32a8c9e36e8d8e0188dae18185ae3d2a2e63ab89d2856a5de0159fde032813237b404f0fa8752013806706f8a4e1e3404f16f83ea00d80860168b0a5f1833a032875285e86da41497a2138839a174819673b403701c803601b8e3900dc08201c806e00d806633782d6020860601c806601b8cde01385be00d8dc602280ca06f9ef66ca408b3718a5e01b8cde90d92521a18392040a3e604f4083020807100dc0164ad806e33d808a016a09601b8f2e150854606f86863cfa25e04f822200d408b2b8806e7f14067181803e01980831819956176406701c806e18198e6020808a389806653c98c683d406701c806e18198e6019808233785be17680ca1b684e1022ccde16f86865eb855a8788b0a0a1822204f818a0aa80c9020d8e601c860601b8162004a18a2c28c26151852e0c18ead01fcc86012406701980770058e3901cc60600f4067005860601987720189521019dcea018814e17640430f78041016cfbe01c8066005877201d8cae138806600580721dc805a1768ada1b48e362fc4077639806501cc606019405b01ba13a3b7826e016406738d8066) (ReplayFast.packedGroup 4 0x3728e46422a8f1002c012006800609b8ae23fd828d000c01e845800609b80122b8828e006854601e8ede5db800a8298bb290f80620458001007c01202c8005006c01200198ce84e8ae209b828e3b78b423e1801e2bf8ffe2288fd61b981861389892006a0a1007c012001907e09b8041006cfe2119852e06440173919cea422a055001c01e00b801a0248016001859600c82c64f0866e4ef4033001801600b8596007801a024945a19b947100bc01e00680920058006004a7ee03f82ca516947219b9409007c02e007803207d815e06f803900cc016003401f00485f23db802e00580069fb80fe00d811e00180320068016007803e0b2943500fc092001a3c248190be0b2940a175859d007c006005801d00dc20609885f225d8e62142a2720738132185855900bce36004401f0b29471006c01600194fe014801a9a793e5006c01653f82c6001401741f8013001803600580120af8212003a1164f7805682f4013001801600d802e00f80fe004801a516803600194fe57091f64768ec6007a6e691894c500fc0fe0048a4e8eea32606c81be1828a066cc8d46980402f0298089007c03e001401300598c600398c603f80060058012007806a28fa0be2b298c6)) (q (ReplayFast.packedGroup 2 0xa3801a14d800609b80120068ae20a380261518e462d0807a3b7908a8b587e27f7976e00588f241f8e2e3c08e863a2849a0034003001826e0048ae2006a1160008f1e0028fc6008801e232945600b88f2010402f004801a67d8005007c01200680023c7800609b8ae20a3854601e8ede) (ReplayFast.packedGroup 1 0x1826e0048ae20a3801a000800a138853600a400b0048ae2001826e))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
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
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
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
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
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
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2753:=zu 53 0 [49,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3304:=zu 63 1 [61,55,47] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3351:=zb 3 0 (by decide)
  intro h8 h16 h22 h70 h72 h78 h84 h90 h94 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32105 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 9 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1154,(R (R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1154,Z1154⟩,⟨Z1850,(zp true [31,38,61] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2647,(zp false [3,53,54] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z194,(zb 38 2 (by decide)),Z194,Z194⟩,⟨(R Z1279 u26 26),(R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u72 72),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2046,(zp false [17,20] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2817,(zp false [17,20,53] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 62 4 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u90 Z1451 90),(zp true [14,28,47] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk107.1.2.1.2.2.1,(zp false [24,54] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2946,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u90 Z929 90),(zp true [14,61] [32] 0 1 (by decide)),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1625,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1625,Z1625⟩,⟨Z2435,(zp false [3,17,54] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3179,(zp false [23,39,63] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 18 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1175,(R (R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1175,Z1175⟩,⟨Z1884,(zp true [35,55,61] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z321 u8 8),(zb 47 1 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u90 Z1349 90),(R (zp true [11,19,61] [] 0 0 (by decide)) u84 84),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2077,(zp false [17,57] [40] 1 0 (by decide)),Z2077,Z2077⟩,⟨Z2847,(zp false [17,27,51] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R Z612 u80 80),(R (R (zp true [7,26] [32] 0 0 (by decide)) u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1510,(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),Z1510,Z1510⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u124 (R u90 Z2988 90) 124),(zp false [20,23,53] [] 0 0 (by decide)),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨Z988,(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),Z988,Z988⟩,⟨Z1643,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1643,Z1643⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3220,(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 26 2 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1191,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),Z1191,Z1191⟩,⟨Z1955,(zp false [3,6] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨Z2748,(zp false [9,17,63] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 53 4 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1383,(zp true [11,47,55] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [20,23] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2867,(zp false [17,33,63] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1579,(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),Z1579,Z1579⟩,⟨bk109.2.1.1.2.2.2,(zp false [39,53] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u124 Z3089 124),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z1005,(R (R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1005,Z1005⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [22,61,62] [] 0 0 (by decide)) u127 127),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3284,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3284,Z3284⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 11 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u22 Z1212 22),(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u70 Z1988 70),(zp false [6,17] [40] 1 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2784 u86 86),(zp false [17,18,20] [] 0 0 (by decide)),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u78 Z498 78),(zb 57 4 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1411,(zp true [14,22,26] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk43.1.2.2.2.1.2,(zp false [20,54] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2884,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u16 Z784 16),(zp true [11,26] [32] 0 1 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1596,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z1596,Z1596⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,9,17] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3105,(zp false [23,27,51] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u22 Z1097 22),(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1781,(zp true [28,47,55] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,30,33] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3322,(zp false [30,33,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 15 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1160,(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1160,Z1160⟩,⟨Z1856,(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),Z1856,Z1856⟩,⟨(R Z2652 u60 60),(zp false [6,17,18] [] 0 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 41 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R u90 Z1286 90),(zp true [11,14,26] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2050,(zp false [17,27] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨(R Z2834 u127 127),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z565,(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u72 72),Z565,Z565⟩,⟨Z1466,(zp true [14,31,47] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.1.2.2,(zp false [27,53] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R (R Z2970 u26 26) u60 60),(zp false [18,39,51] [] 0 0 (by decide)),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨Z957,(R (zp true [19,35] [16] 1 0 (by decide)) u84 84),Z957,Z957⟩,⟨Z1629,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u84 84) u127 127),Z1629,Z1629⟩,⟨(R Z2483 u80 80),(zp false [3,18,23] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3184,(zp false [23,53,63] [] 0 0 (by decide)),Z3184,Z3184⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 20 3 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1179,(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),Z1179,Z1179⟩,⟨Z1888,(R (zp true [37,47,62] [] 0 0 (by decide)) u127 127),Z1888,Z1888⟩,⟨bk113.2.2.1.1.2.1,(zp false [6,27,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z341,(zb 48 0 (by decide)),Z341,Z341⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [11,28,31] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2083,(zp false [18,20] [40] 1 0 (by decide)),Z2083,Z2083⟩,⟨Z2851,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2851,Z2851⟩⟩,⟨⟨(R Z616 u80 80),(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1516 u94 94),(zp true [14,47,61] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.1.2.2.2.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk43.2.2.2.2.2.2,(zp false [20,24,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨Z993,(zp true [37,38] [32] 0 1 (by decide)),Z993,Z993⟩,⟨Z1656,(zp true [22,35,47] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3236,(zp false [27,51,63] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z88,(zb 27 0 (by decide)),Z88,Z88⟩,⟨Z1196,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),Z1196,Z1196⟩,⟨(R Z1967 u6 6),(zp false [3,27] [46] 0 1 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u22 Z2754 22),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z459,(m.conC 3 (by decide)),Z459,Z459⟩,⟨Z1388,(R (zp true [11,55,62] [] 0 0 (by decide)) u127 127),Z1388,Z1388⟩,⟨Z2155,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z2155,Z2155⟩,⟨Z2872,(zp false [17,51,53] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨Z724,(R (R (zp true [7,55] [16] 1 0 (by decide)) u8 8) u72 72),Z724,Z724⟩,⟨Z1583,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),Z1583,Z1583⟩,⟨bk109.1.2.1.2.2.1,(zp false [53,54] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u124 Z3093 124),(zp false [20,30,53] [] 0 0 (by decide)),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z1009,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),Z1009,Z1009⟩,⟨Z1731,(zp true [26,31,47] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3304,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 33 3 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1226 u8 8),(R (R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2003,(zp false [6,20] [46] 0 1 (by decide)),Z2003,Z2003⟩,⟨Z2795,(zp false [17,18,30] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z503 78),(m.conC 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1421,(zp true [14,22,47] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.1.2.2.2.2.1,(zp false [23,27] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2888,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(zp true [11,47] [32] 0 1 (by decide)),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1603,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u84 84) u127 127),Z1603,Z1603⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,9,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u22 Z1104 22),(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [28,55,62] [] 0 0 (by decide)) u127 127),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3328,(zp false [39,51,53] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 17 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1164,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),Z1164,Z1164⟩,⟨Z1870,(zp true [31,55,61] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2660,(zp false [6,17,51] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 42 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u90 Z1335 90),(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2055,(zp false [17,30] [46] 0 1 (by decide)),Z2055,Z2055⟩,⟨(R Z2838 u127 127),(zp false [17,23,53] [] 0 0 (by decide)),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [7,14] [32] 0 0 (by decide)) u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1477,(zp true [14,35,41] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u124 Z2975 124),(zp false [18,53,54] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z962,(zp true [22,47] [32] 0 1 (by decide)),Z962,Z962⟩,⟨(R u16 Z1633 16),(zp true [22,26,41] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,18,33] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3198,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3198,Z3198⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 21 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1183,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u72 72),Z1183,Z1183⟩,⟨bk45.1.2.1.1.2.1,(zp true [41,47,61] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z345,(zb 48 5 (by decide)),Z345,Z345⟩,⟨Z1361,(zp true [11,35,38] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2092,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z2092,Z2092⟩,⟨Z2855,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u22 Z1528 22),(R (zp true [14,61,62] [] 0 0 (by decide)) u127 127),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [20,27,51] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨Z997,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),Z997,Z997⟩,⟨(R (R Z1672 u80 80) u94 94),(R (zp true [22,37,62] [] 0 0 (by decide)) u127 127),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,23,27] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3267,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3267,Z3267⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 27 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1200,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),Z1200,Z1200⟩,⟨Z1975,(zp false [3,39] [40] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2768,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R Z483 u26 26),(zb 55 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1394,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z1394,Z1394⟩,⟨Z2178,(zp false [20,33] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2876,(zp false [17,53,63] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨Z764,(R (R (zp true [7,61] [32] 0 0 (by decide)) u8 8) u72 72),Z764,Z764⟩,⟨Z1587,(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),Z1587,Z1587⟩,⟨(R u109 Z2328 109),(zp false [57,63] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3097 124),(zp false [20,51,53] [] 0 0 (by decide)),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z1082,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),Z1082,Z1082⟩,⟨Z1755,(zp true [26,47,61] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨(R u124 Z3308 124),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨Z176,(zb 35 1 (by decide)),Z176,Z176⟩,⟨(R (R (R Z1250 u72 72) u84 84) u86 86),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Z1250 u72 72) u84 84) u86 86),(R (R (R Z1250 u72 72) u84 84) u86 86)⟩,⟨Z2020,(zp false [6,30] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨Z2806,(zp false [17,18,54] [] 0 0 (by decide)),Z2806,Z2806⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 61 3 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R Z1436 u26 26) u60 60),(zp true [14,26,28] [] 0 0 (by decide)),(R (R Z1436 u26 26) u60 60),(R (R Z1436 u26 26) u60 60)⟩,⟨bk107.1.2.2.2.1.1,(zp false [23,39] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2892,(zp false [18,27,53] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [14,26] [16] 1 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1610,(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [3,17,24] [] 0 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u22 Z1113 22),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨bk107.1.1.2.2.2.2,(zp true [31,35,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 18 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1169,(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72),Z1169,Z1169⟩,⟨Z1879,(zp true [35,37,61] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u124 Z2671 124),(zp false [6,18,53] [] 0 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 44 0 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u90 Z1342 90),(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2063,(zp false [17,53] [40] 1 0 (by decide)),Z2063,Z2063⟩,⟨Z2842,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z2842,Z2842⟩⟩,⟨⟨Z599,(R (R (zp true [7,22] [16] 1 0 (by decide)) u8 8) u72 72),Z599,Z599⟩,⟨Z1505,(zp true [14,37,61] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨(R u124 Z2984 124),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z983 u84 84),(zp true [28,47] [16] 1 0 (by decide)),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1638,(zp true [22,28,38] [] 0 0 (by decide)),Z1638,Z1638⟩,⟨(R u49 Z2505 49),(zp false [3,18,54] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3207 u94 94),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 24 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1187,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),Z1187,Z1187⟩,⟨bk109.1.1.2.2.2.2,(zp true [47,55,61] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2734,(zp false [9,17,18] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R Z349 u72 72),(zb 51 4 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1369,(zp true [11,37,47] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨(R Z2100 u72 72),(zp false [18,53] [40] 1 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2860,(zp false [17,30,51] [] 0 0 (by decide)),Z2860,Z2860⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,38] [16] 1 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1574,(R (zp true [19,22,35] [] 0 0 (by decide)) u84 84),Z1574,Z1574⟩,⟨bk109.1.2.2.2.1,(zp false [30,51] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u124 Z3080 124),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z1001,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),Z1001,Z1001⟩,⟨(R (R Z1677 u80 80) u94 94),(zp true [22,47,61] [] 0 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2521 113),(zp false [3,23,51] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3274,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z3274,Z3274⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 30 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u22 Z1205 22),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u70 Z1984 70),(zp false [3,51] [46] 0 1 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2777,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u90 Z488 90),(zb 56 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1407,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1407,Z1407⟩,⟨Z2203,(zp false [20,51] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨Z2880,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2880,Z2880⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R (zp true [7,62] [32] 0 1 (by decide)) u8 8) u72 72) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1591,(R (R (zp true [19,28,62] [] 0 0 (by decide)) u84 84) u127 127),Z1591,Z1591⟩,⟨bk45.2.1.2.2.1,(zp false [3,6,27] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u124 Z3101 124),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z1091 u86 86),(R (R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1774,(zp true [28,31,47] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3317,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(zb 37 3 (by decide)),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1254,(R (R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1254,Z1254⟩,⟨Z2029,(zp false [9,20] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨Z2811,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2811,Z2811⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(m.conC 6 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u124 (R u90 Z1443 90) 124),(zp true [14,26,55] [] 0 0 (by decide)),(R u124 (R u90 Z1443 90) 124),(R u124 (R u90 Z1443 90) 124)⟩,⟨bk107.2.1.1.1.2.2,(zp false [23,53] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,47] [16] 1 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1621 u127 127),(R (R (zp true [19,37,62] [] 0 0 (by decide)) u84 84) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,17,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3169,(zp false [23,30,53] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨Z1148,(R (R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1148,Z1148⟩,⟨Z1838,(zp true [31,37,55] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,39,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 9 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1155,(R (R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1155,Z1155⟩,⟨Z1851,(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),Z1851,Z1851⟩,⟨(R Z2649 u60 60),(zp false [3,53,57] [] 0 0 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 38 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u90 Z1281 90),(R (R (R (zp true [7,55,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2047,(zp false [17,20] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2819,(zp false [17,20,54] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 62 5 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u124 (R u90 Z1452 90) 124),(zp true [14,28,55] [] 0 0 (by decide)),(R u124 (R u90 Z1452 90) 124),(R u124 (R u90 Z1452 90) 124)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2952,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z2952,Z2952⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1626,(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),Z1626,Z1626⟩,⟨(R u16 Z2455 16),(zp false [3,17,57] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3180,(zp false [23,51,53] [] 0 0 (by decide)),Z3180,Z3180⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 20 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1176,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),Z1176,Z1176⟩,⟨Z1885,(R (zp true [35,61,62] [] 0 0 (by decide)) u127 127),Z1885,Z1885⟩,⟨bk49.2.2.1.2.1,(zp false [6,23,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z323 u8 8),(zb 47 3 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u90 Z1353 90),(R (R (zp true [11,19,62] [] 0 0 (by decide)) u84 84) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2078,(zp false [17,57] [46] 0 1 (by decide)),Z2078,Z2078⟩,⟨Z2848,(zp false [17,27,53] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1513 u94 94),(zp true [14,41,47] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨(R u90 Z2990 90),(zp false [20,23,54] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z990,(zp true [35,37] [32] 0 1 (by decide)),Z990,Z990⟩,⟨(R u16 Z1644 16),(zp true [22,31,47] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3232,(zp false [27,30,53] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 26 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1192,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),Z1192,Z1192⟩,⟨Z1964,(zp false [3,17] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨(R u22 Z2749 22),(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 54 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1385,(zp true [11,47,61] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [20,24] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2868,(zp false [17,39,51] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1580,(R (zp true [19,22,55] [] 0 0 (by decide)) u84 84),Z1580,Z1580⟩,⟨bk109.2.1.1.1.2,(zp false [51,53] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u124 Z3090 124),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z1006,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),Z1006,Z1006⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [26,28,31] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨(R u124 Z3301 124),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨Z139,(zb 33 0 (by decide)),Z139,Z139⟩,⟨(R u22 Z1214 22),(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u70 Z1989 70),(zp false [6,17] [46] 0 1 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2785 u86 86),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u90 Z499 90),(m.conC 2 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1413,(zp true [14,22,28] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk43.2.1.1.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2885,(zp false [18,23,51] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R u16 Z787 16),(zp true [11,35] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1599,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Z1599,Z1599⟩,⟨bk109.2.2.1.1.2,(zp false [3,9,20] [] 0 0 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [23,27,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u22 Z1099 22),(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1782,(zp true [28,47,61] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3324,(zp false [30,33,63] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 17 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1161,(R (R (R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72) u84 84) u127 127),Z1161,Z1161⟩,⟨Z1858,(zp true [31,47,55] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R Z2653 u60 60),(zp false [6,17,20] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 41 1 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R u90 Z1287 90),(zp true [11,14,28] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2051,(zp false [17,27] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨(R Z2835 u127 127),(zp false [17,23,30] [] 0 0 (by decide)),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,11] [32] 0 0 (by decide)) u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1467,(zp true [14,31,55] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.2.1.2.1,(zp false [27,53] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z2971 u26 26),(zp false [18,39,53] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z958,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),Z958,Z958⟩,⟨Z1630,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u84 84) u127 127),Z1630,Z1630⟩,⟨(R Z2484 u80 80),(zp false [3,18,27] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3186,(zp false [23,54,63] [] 0 0 (by decide)),Z3186,Z3186⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 20 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1180,(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),Z1180,Z1180⟩,⟨Z1889,(R (zp true [37,61,62] [] 0 0 (by decide)) u127 127),Z1889,Z1889⟩,⟨bk113.2.2.1.1.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z342,(zb 48 1 (by decide)),Z342,Z342⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [11,28,47] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2086,(zp false [18,20] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨Z2852,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R Z617 u80 80),(R (R (zp true [7,31] [16] 0 0 (by decide)) u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1517 u94 94),(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.2.1.1.1.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z994,(zp true [38,61] [32] 0 0 (by decide)),Z994,Z994⟩,⟨Z1658,(zp true [22,35,61] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk113.1.1.2.1.1,(zp false [3,20,53] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3237,(zp false [27,53,63] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 27 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1197,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u72 72),Z1197,Z1197⟩,⟨(R Z1969 u6 6),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2755,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z2755,Z2755⟩⟩,⟨⟨Z463,(zb 54 4 (by decide)),Z463,Z463⟩,⟨Z1391,(R (zp true [11,61,62] [] 0 0 (by decide)) u127 127),Z1391,Z1391⟩,⟨Z2175,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z2175,Z2175⟩,⟨Z2873,(zp false [17,51,54] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R u16 Z726 16),(R (R (zp true [7,55] [32] 0 0 (by decide)) u8 8) u72 72),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1584,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Z1584,Z1584⟩,⟨bk109.1.2.1.2.1,(zp false [53,57] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u124 Z3094 124),(zp false [20,30,63] [] 0 0 (by decide)),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z1042,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),Z1042,Z1042⟩,⟨Z1742,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),Z1742,Z1742⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,27,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3305,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(zb 33 4 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1236,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Z1236,Z1236⟩,⟨Z2006,(zp false [6,27] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨Z2796,(zp false [17,18,39] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zb 61 0 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1430,(zp true [14,22,55] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2889,(zp false [18,24,53] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,55] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1604,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,17,18] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u22 Z1106 22),(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [28,61,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,33,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3333,(zp false [39,54,63] [] 0 0 (by decide)),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 17 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1166,(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),Z1166,Z1166⟩,⟨Z1873,(R (zp true [31,55,62] [] 0 0 (by decide)) u127 127),Z1873,Z1873⟩,⟨(R u124 Z2662 124),(zp false [6,17,53] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 42 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u90 Z1336 90),(R (zp true [11,19,22] [] 0 0 (by decide)) u84 84),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2057,(zp false [17,39] [40] 1 0 (by decide)),Z2057,Z2057⟩,⟨(R Z2839 u127 127),(zp false [17,23,54] [] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u16 Z584 16),(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1483,(zp true [14,35,47] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u124 (R u90 Z2976 90) 124),(zp false [18,53,63] [] 0 0 (by decide)),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨Z979,(zp true [22,61] [16] 1 0 (by decide)),Z979,Z979⟩,⟨Z1634,(zp true [22,26,47] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3201,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z3201,Z3201⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 22 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1184,(R (R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1184,Z1184⟩,⟨bk109.1.1.2.1.1,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z346,(zb 51 0 (by decide)),Z346,Z346⟩,⟨Z1362,(zp true [11,35,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R Z2097 u72 72),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2857,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2857,Z2857⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u22 Z1534 22),(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2312 45),(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk107.2.2.1.2.2.2,(zp false [20,27,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z998,(zp true [47,55] [16] 1 0 (by decide)),Z998,Z998⟩,⟨(R Z1673 u94 94),(zp true [22,41,47] [] 0 0 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3268,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3268,Z3268⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 28 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1201,(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),Z1201,Z1201⟩,⟨(R u70 Z1976 70),(zp false [3,39] [40] 1 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2771,(zp false [9,27,53] [] 0 0 (by decide)),Z2771,Z2771⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 55 3 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1395,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),Z1395,Z1395⟩,⟨Z2195,(zp false [20,39] [40] 1 0 (by decide)),Z2195,Z2195⟩,⟨Z2877,(zp false [17,54,63] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨Z767,(R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u72 72),Z767,Z767⟩,⟨Z1588,(R (zp true [19,26,61] [] 0 0 (by decide)) u84 84),Z1588,Z1588⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,6,17] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u124 Z3098 124),(zp false [20,51,63] [] 0 0 (by decide)),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z1083,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),Z1083,Z1083⟩,⟨Z1756,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1756,Z1756⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨(R u124 Z3309 124),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨Z182,(zb 35 4 (by decide)),Z182,Z182⟩,⟨(R (R Z1251 u72 72) u86 86),(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨Z2021,(zp false [6,51] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨Z2807,(zp false [17,18,63] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 61 4 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R Z1439 u26 26) u60 60),(zp true [14,26,31] [] 0 0 (by decide)),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨bk107.1.2.2.1.2.1,(zp false [23,39] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk49.2.2.2.1.2.2,(zp false [18,27,63] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,26] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1612,(R (R (zp true [19,35,62] [] 0 0 (by decide)) u84 84) u127 127),Z1612,Z1612⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,17,27] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨bk109.2.2.1.2.1,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u22 (R Z1118 u6 6) 22),(R (R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R u22 (R Z1118 u6 6) 22),(R u22 (R Z1118 u6 6) 22)⟩,⟨bk107.1.1.2.2.2.1,(zp true [31,35,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 18 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1170,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),Z1170,Z1170⟩,⟨Z1881,(R (zp true [35,37,62] [] 0 0 (by decide)) u127 127),Z1881,Z1881⟩,⟨(R Z2677 u84 84),(zp false [6,20,23] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(zb 44 1 (by decide)),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨(R u90 Z1343 90),(R (zp true [11,19,38] [] 0 0 (by decide)) u84 84),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2066,(zp false [17,53] [46] 0 1 (by decide)),Z2066,Z2066⟩,⟨Z2843,(zp false [17,27,30] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨Z605,(R (R (zp true [7,22] [32] 0 0 (by decide)) u8 8) u72 72),Z605,Z605⟩,⟨Z1506,(zp true [14,38,47] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.2.1.2.1.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u124 (R u90 Z2985 90) 124),(zp false [20,23,30] [] 0 0 (by decide)),(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩,⟨⟨(R Z984 u84 84),(zp true [31,47] [16] 1 0 (by decide)),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u16 Z1639 16),(zp true [22,28,41] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.1.2.1,(zp false [3,18,63] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R Z3208 u94 94),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 24 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1188,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u72 72),Z1188,Z1188⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [47,55,62] [] 0 0 (by decide)) u127 127),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2736,(zp false [9,17,20] [] 0 0 (by decide)),Z2736,Z2736⟩⟩,⟨⟨(R Z350 u72 72),(zb 51 5 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1371,(zp true [11,37,55] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R Z2101 u72 72),(zp false [18,54] [46] 0 1 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2862,(zp false [17,30,53] [] 0 0 (by decide)),Z2862,Z2862⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,38] [32] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1575,(R (zp true [19,22,37] [] 0 0 (by decide)) u84 84),Z1575,Z1575⟩,⟨bk109.2.1.1.1.1,(zp false [30,53] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u124 Z3083 124),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z1002,(R (zp true [55,62] [32] 0 1 (by decide)) u127 127),Z1002,Z1002⟩,⟨Z1678,(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),Z1678,Z1678⟩,⟨Z2522,(zp false [3,23,53] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3278,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3278,Z3278⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1206,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u72 72),Z1206,Z1206⟩,⟨(R u70 Z1985 70),(zp false [3,53] [46] 0 1 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2781,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zb 57 0 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1408,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1408,Z1408⟩,⟨Z2204,(zp false [20,53] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨Z2881,(zp false [18,20,51] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨(R Z775 u80 80),(zp true [11,14] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1592,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z1592,Z1592⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u124 Z3102 124),(zp false [23,24,53] [] 0 0 (by decide)),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z1093 u86 86),(R (R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1778,(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),Z1778,Z1778⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3318,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(zb 37 4 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1275 u26 26),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2032,(zp false [9,23] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z2812,(zp false [17,20,30] [] 0 0 (by decide)),Z2812,Z2812⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 62 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1445,(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),Z1445,Z1445⟩,⟨bk107.2.1.1.2.1.1,(zp false [23,57] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z883,(zp true [14,47] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R Z1622 u127 127),(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,17,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3171,(zp false [23,30,57] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨Z1149,(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1149,Z1149⟩,⟨Z1840,(zp true [31,37,61] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 11 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1158,(R (R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1158,Z1158⟩,⟨Z1852,(zp true [31,41,47] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨(R Z2650 u60 60),(zp false [3,53,63] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 39 2 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R u90 Z1283 90),(R (R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2048,(zp false [17,23] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z2820,(zp false [17,20,63] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7] [16,32] 1 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u124 (R u90 Z1455 90) 124),(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),(R u124 (R u90 Z1455 90) 124),(R u124 (R u90 Z1455 90) 124)⟩,⟨(R u107 Z2241 107),(zp false [27,30] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2963,(zp false [18,30,51] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨Z936,(R (zp true [19,26] [16] 1 0 (by decide)) u84 84),Z936,Z936⟩,⟨Z1627,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u127 127),Z1627,Z1627⟩,⟨Z2456,(zp false [3,17,63] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3181,(zp false [23,51,63] [] 0 0 (by decide)),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 20 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1177,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),Z1177,Z1177⟩,⟨Z1886,(zp true [37,47,55] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.2.1,(zp false [6,23,54] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z326,(zb 47 4 (by decide)),Z326,Z326⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [11,22,61] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2080,(zp false [17,63] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨Z2849,(zp false [17,27,54] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨(R Z614 u80 80),(R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1514 u94 94),(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u90 Z2991 90),(zp false [20,23,57] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z991,(zp true [35,38] [32] 0 1 (by decide)),Z991,Z991⟩,⟨(R u16 Z1645 16),(zp true [22,31,61] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3234,(zp false [27,39,53] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 26 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1193,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),Z1193,Z1193⟩,⟨(R Z1965 u6 6),(zp false [3,20] [40] 1 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u22 Z2750 22),(zp false [9,20,23] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 54 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1386,(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),Z1386,Z1386⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [20,27] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2869,(zp false [17,39,53] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1581,(R (zp true [19,22,61] [] 0 0 (by decide)) u84 84),Z1581,Z1581⟩,⟨bk109.1.2.1.2.2.2,(zp false [51,54] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u124 Z3091 124),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z1007,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),Z1007,Z1007⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [26,28,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.2.1,(zp false [3,27,30] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨(R u124 Z3302 124),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨Z141,(zb 33 1 (by decide)),Z141,Z141⟩,⟨(R u22 Z1216 22),(R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1990,(zp false [6,18] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨(R Z2786 u86 86),(zp false [17,18,27] [] 0 0 (by decide)),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u90 Z501 90),(m.conC 8 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1418,(zp true [14,22,31] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.1.2.1.2.2.2,(zp false [20,63] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2886,(zp false [18,23,53] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨(R u16 Z796 16),(zp true [11,37] [32] 0 1 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1600,(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),Z1600,Z1600⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨bk45.2.2.2.1.2.2,(zp false [23,27,63] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨(R u22 Z1100 22),(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1784,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),Z1784,Z1784⟩,⟨Z2574,(zp false [3,30,51] [] 0 0 (by decide)),Z2574,Z2574⟩,⟨Z3326,(zp false [30,53,63] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 17 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1162,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),Z1162,Z1162⟩,⟨Z1862,(zp true [31,47,61] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R Z2654 u60 60),(zp false [6,17,27] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 41 3 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1293,(zp true [11,14,47] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2052,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2052,Z2052⟩,⟨Z2836,(zp false [17,23,39] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1468,(zp true [14,31,61] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.2.1.1,(zp false [27,54] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R (R Z2972 u26 26) u60 60),(zp false [18,51,53] [] 0 0 (by decide)),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨Z959,(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),Z959,Z959⟩,⟨(R u16 Z1631 16),(zp true [22,26,28] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2485 u80 80),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3189,(zp false [24,27,53] [] 0 0 (by decide)),Z3189,Z3189⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 20 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1181,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),Z1181,Z1181⟩,⟨Z1890,(R (zp true [38,47,62] [] 0 0 (by decide)) u127 127),Z1890,Z1890⟩,⟨bk113.2.2.2.1.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z343,(zb 48 2 (by decide)),Z343,Z343⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [11,31,61] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2087,(zp false [18,23] [46] 0 1 (by decide)),Z2087,Z2087⟩,⟨Z2853,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2853,Z2853⟩⟩,⟨⟨Z618,(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),Z618,Z618⟩,⟨(R u22 Z1521 22),(zp true [14,55,61] [] 0 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [20,27,33] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨Z995,(zp true [41,55] [32] 0 1 (by decide)),Z995,Z995⟩,⟨Z1660,(zp true [22,37,47] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk113.1.2.1.1.1,(zp false [3,20,54] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3264,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 27 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1198,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u72 72),Z1198,Z1198⟩,⟨Z1972,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1972,Z1972⟩,⟨Z2762,(zp false [9,23,30] [] 0 0 (by decide)),Z2762,Z2762⟩⟩,⟨⟨Z474,(zb 54 5 (by decide)),Z474,Z474⟩,⟨Z1392,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1392,Z1392⟩,⟨Z2176,(zp false [20,30] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z2874,(zp false [17,51,63] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [7,55] [32] 0 1 (by decide)) u8 8) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1585,(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),Z1585,Z1585⟩,⟨bk109.1.2.1.1.2,(zp false [53,63] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u124 Z3095 124),(zp false [20,39,53] [] 0 0 (by decide)),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u22 Z1044 22),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1745,(zp true [26,37,47] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,27,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3306,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 33 5 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u86 86),(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Z1248 u72 72) u84 84) u86 86),(R (R (R Z1248 u72 72) u84 84) u86 86)⟩,⟨Z2017,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z2017,Z2017⟩,⟨Z2797,(zp false [17,18,51] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨Z512,(zb 61 1 (by decide)),Z512,Z512⟩,⟨(R Z1434 u26 26),(zp true [14,22,61] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2890,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,61] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1606,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1606,Z1606⟩,⟨bk109.2.1.2.1.2,(zp false [3,17,20] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨bk109.2.2.2.1.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u22 Z1108 22),(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨bk107.1.1.2.2.1.2,(zp true [31,35,37] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,33,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3351,(zp false [51,53,57] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 17 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1167,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72),Z1167,Z1167⟩,⟨Z1875,(R (zp true [31,61,62] [] 0 0 (by decide)) u127 127),Z1875,Z1875⟩,⟨(R u124 Z2665 124),(zp false [6,17,63] [] 0 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 42 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u90 Z1337 90),(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2060,(zp false [17,39] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨Z2840,(zp false [17,23,63] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨Z589,(R (R (R (zp true [7,19] [16] 1 0 (by decide)) u8 8) u72 72) u84 84),Z589,Z589⟩,⟨Z1490,(zp true [14,37,47] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z2978,(zp false [20,23,24] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨Z980,(zp true [22,61] [32] 0 1 (by decide)),Z980,Z980⟩,⟨(R u16 Z1635 16),(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3205,(zp false [24,30,53] [] 0 0 (by decide)),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 23 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1185,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),Z1185,Z1185⟩,⟨bk109.1.1.2.2.1,(zp true [41,55,61] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z347 u72 72),(zb 51 1 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1365,(zp true [11,35,47] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R Z2098 u72 72),(zp false [18,30] [46] 0 1 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2858,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2858,Z2858⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [7,37] [32] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1572,(R (zp true [19,22,28] [] 0 0 (by decide)) u84 84),Z1572,Z1572⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [20,27,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z999,(zp true [47,55] [32] 0 1 (by decide)),Z999,Z999⟩,⟨(R (R Z1674 u80 80) u94 94),(zp true [22,41,61] [] 0 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3272,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3272,Z3272⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 28 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u22 Z1202 22),(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u70 Z1979 70),(zp false [3,39] [46] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2772,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z2772,Z2772⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(m.conC 9 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1397,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z1397,Z1397⟩,⟨Z2201,(zp false [20,39] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨Z2878,(zp false [18,20,23] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R (zp true [7,62] [16] 1 0 (by decide)) u8 8) u72 72) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1589,(R (R (zp true [19,26,62] [] 0 0 (by decide)) u84 84) u127 127),Z1589,Z1589⟩,⟨bk45.2.2.1.1.1,(zp false [3,6,18] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u124 Z3099 124),(zp false [20,53,54] [] 0 0 (by decide)),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z1089 u86 86),(R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1769,(R (zp true [26,55,62] [] 0 0 (by decide)) u127 127),Z1769,Z1769⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3310,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(zb 37 0 (by decide)),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2025,(zp false [6,53] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨Z2809,(zp false [17,20,23] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 61 5 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u90 Z1440 90),(zp true [14,26,38] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.1.2.2.1.2.2,(zp false [23,51] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk49.2.2.2.1.1,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,31] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1615,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1615,Z1615⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R Z3153 u127 127),(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u22 (R Z1119 u6 6) 22),(R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨bk107.1.2.1.1.1,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.2.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 18 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1172,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u8 8) u72 72),Z1172,Z1172⟩,⟨Z1882,(zp true [35,47,61] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2681,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z300,(m.conC 4 (by decide)),Z300,Z300⟩,⟨(R u90 Z1347 90),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2072 u8 8),(zp false [17,54] [40] 1 0 (by decide)),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2845,(zp false [17,27,33] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨Z607,(R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72),Z607,Z607⟩,⟨Z1507,(zp true [14,38,55] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u124 Z2986 124),(zp false [20,23,39] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z985 u84 84),(zp true [31,55] [32] 0 1 (by decide)),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u16 Z1641 16),(zp true [22,28,47] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R Z3209 u94 94),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 24 2 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1189,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u72 72),Z1189,Z1189⟩,⟨Z1939,(R (zp true [47,61,62] [] 0 0 (by decide)) u127 127),Z1939,Z1939⟩,⟨(R u22 Z2743 22),(zp false [9,17,23] [] 0 0 (by decide)),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R Z351 u72 72),(zb 53 0 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1377,(zp true [11,37,61] [] 0 0 (by decide)),Z1377,Z1377⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [18,63] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2864,(zp false [17,30,63] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1576,(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),Z1576,Z1576⟩,⟨bk109.1.2.2.1.2,(zp false [30,54] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u124 Z3085 124),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z1003,(R (zp true [61,62] [32] 0 1 (by decide)) u127 127),Z1003,Z1003⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [22,55,61] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,23,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3279,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3279,Z3279⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 31 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1208,(R (R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1208,Z1208⟩,⟨Z1986,(zp false [3,54] [46] 0 1 (by decide)),Z1986,Z1986⟩,⟨(R Z2782 u86 86),(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u78 Z496 78),(zb 57 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1409,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z1409,Z1409⟩,⟨Z2205,(zp false [20,53] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨Z2882,(zp false [18,20,53] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨Z776,(R (zp true [11,19] [16] 1 0 (by decide)) u84 84),Z776,Z776⟩,⟨Z1593,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Z1593,Z1593⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R u124 Z3103 124),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z1094,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),Z1094,Z1094⟩,⟨Z1779,(zp true [28,35,47] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3320,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(zb 38 0 (by decide)),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1276 u26 26),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u72 72),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2043,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z2043,Z2043⟩,⟨Z2813,(zp false [17,20,39] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 62 2 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u124 Z1446 124),(zp true [14,28,31] [] 0 0 (by decide)),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨bk107.2.1.1.1.2.1,(zp false [23,63] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u22 Z895 22),(zp true [14,55] [32] 0 1 (by decide)),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨(R Z1623 u127 127),(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,17,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3173,(zp false [23,33,53] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨Z1151,(R (R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1151,Z1151⟩,⟨Z1841,(R (zp true [31,37,62] [] 0 0 (by decide)) u127 127),Z1841,Z1841⟩,⟨Z2626,(zp false [3,51,54] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 14 4 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1159,(R (R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1159,Z1159⟩,⟨Z1853,(zp true [31,41,61] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2651,(zp false [3,57,63] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 39 5 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R u90 Z1284 90),(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2049,(zp false [17,23] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨Z2823,(zp false [17,23,27] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨Z559,(zp true [11] [16,32] 0 1 (by decide)),Z559,Z559⟩,⟨(R u124 Z1458 124),(zp true [14,31,38] [] 0 0 (by decide)),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2242,(zp false [27,51] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨(R (R Z2968 u26 26) u60 60),(zp false [18,30,53] [] 0 0 (by decide)),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨Z941,(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),Z941,Z941⟩,⟨(R u16 Z1628 16),(R (zp true [19,55,61] [] 0 0 (by decide)) u84 84),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2482,(zp false [3,18,20] [] 0 0 (by decide)),Z2482,Z2482⟩,⟨Z3182,(zp false [23,53,57] [] 0 0 (by decide)),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z35,(zb 20 2 (by decide)),Z35,Z35⟩,⟨Z1178,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),Z1178,Z1178⟩,⟨Z1887,(zp true [37,47,61] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z340,(m.conC 10 (by decide)),Z340,Z340⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [11,26,47] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2081,(zp false [17,63] [46] 0 1 (by decide)),Z2081,Z2081⟩,⟨Z2850,(zp false [17,27,63] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z615,(R (R (zp true [7,28] [32] 0 0 (by decide)) u8 8) u72 72),Z615,Z615⟩,⟨(R Z1515 u94 94),(zp true [14,47,55] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u124 bk107.2.2.1.1.1 124),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨bk43.2.2.2.1.1,(zp false [20,23,63] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z992,(zp true [35,61] [32] 0 1 (by decide)),Z992,Z992⟩,⟨Z1647,(R (zp true [22,31,62] [] 0 0 (by decide)) u127 127),Z1647,Z1647⟩,⟨bk113.1.1.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3235,(zp false [27,51,53] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 26 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1194,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),Z1194,Z1194⟩,⟨(R Z1966 u6 6),(zp false [3,20] [46] 0 1 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u22 Z2753 22),(zp false [9,20,27] [] 0 0 (by decide)),(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨Z455,(zb 54 2 (by decide)),Z455,Z455⟩,⟨Z1387,(zp true [11,55,61] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [20,27] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2870,(zp false [17,39,63] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1582,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u127 127),Z1582,Z1582⟩,⟨bk109.1.2.2.1.1,(zp false [51,63] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u124 Z3092 124),(zp false [20,30,51] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z1008,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),Z1008,Z1008⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,27,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨(R u124 Z3303 124),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨Z161,(zb 33 2 (by decide)),Z161,Z161⟩,⟨Z1219,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u72 72),Z1219,Z1219⟩,⟨Z1996,(zp false [6,20] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2787,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(m.conC 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1419,(zp true [14,22,38] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨(R u43 Z2225 43),(zp false [20,63] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2887,(zp false [18,23,63] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(zp true [11,41] [32] 0 1 (by decide)),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1601,(R (zp true [19,31,61] [] 0 0 (by decide)) u84 84),Z1601,Z1601⟩,⟨bk109.2.1.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u22 Z1102 22),(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨bk43.1.1.2.1.2.2,(zp true [28,55,61] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2575,(zp false [3,30,53] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3327,(zp false [33,51,53] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 17 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1163,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),Z1163,Z1163⟩,⟨Z1867,(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),Z1867,Z1867⟩,⟨(R u124 Z2659 124),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 41 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1306,(zp true [11,14,55] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2054,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2054,Z2054⟩,⟨(R Z2837 u127 127),(zp false [17,23,51] [] 0 0 (by decide)),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨Z579,(R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72),Z579,Z579⟩,⟨Z1471,(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),Z1471,Z1471⟩,⟨bk43.2.1.2.2.2.1,(zp false [27,63] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u124 Z2973 124),(zp false [18,51,54] [] 0 0 (by decide)),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z960,(R (R (zp true [19,62] [16] 1 0 (by decide)) u84 84) u127 127),Z960,Z960⟩,⟨Z1632,(zp true [22,26,31] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨(R Z2486 u80 80),(zp false [3,18,30] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3195,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 21 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1182,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u72 72),Z1182,Z1182⟩,⟨bk45.1.1.2.2.1,(R (zp true [38,61,62] [] 0 0 (by decide)) u127 127),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z344,(zb 48 4 (by decide)),Z344,Z344⟩,⟨Z1360,(zp true [11,35,37] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2089,(zp false [18,27] [46] 0 1 (by decide)),Z2089,Z2089⟩,⟨Z2854,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2854,Z2854⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1523,(R (zp true [14,55,62] [] 0 0 (by decide)) u127 127),Z1523,Z1523⟩,⟨bk45.1.2.2.1.1,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [20,27,39] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨Z996,(zp true [41,61] [32] 0 1 (by decide)),Z996,Z996⟩,⟨Z1669,(zp true [22,37,61] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,20,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3266,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3266,Z3266⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 27 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1199,(R (R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1199,Z1199⟩,⟨(R u70 Z1973 70),(zp false [3,30] [46] 0 1 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2763,(zp false [9,23,53] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zb 55 0 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1393,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1393,Z1393⟩,⟨Z2177,(zp false [20,30] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨Z2875,(zp false [17,53,54] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨Z750,(R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u72 72),Z750,Z750⟩,⟨Z1586,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Z1586,Z1586⟩,⟨bk109.2.1.2.1.1,(zp false [54,63] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u124 Z3096 124),(zp false [20,39,63] [] 0 0 (by decide)),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z1068,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),Z1068,Z1068⟩,⟨Z1754,(zp true [26,37,61] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,27,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨(R u124 Z3307 124),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z165,(zb 35 0 (by decide)),Z165,Z165⟩,⟨(R (R Z1249 u84 84) u86 86),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1249 u84 84) u86 86),(R (R Z1249 u84 84) u86 86)⟩,⟨Z2018,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z2018,Z2018⟩,⟨Z2801,(zp false [17,18,53] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨bk43.1.1.1.1.1,(m.conC 7 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R (R Z1435 u26 26) u60 60),(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨bk107.2.1.1.1.1,(zp false [23,33] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2891,(zp false [18,27,51] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1609,(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),Z1609,Z1609⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,17,23] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R u22 Z1110 22),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨bk107.1.1.2.2.1.1,(zp true [31,35,38] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,33,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 18 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1168,(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),Z1168,Z1168⟩,⟨Z1878,(zp true [35,37,47] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨(R u124 Z2668 124),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 42 4 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u90 Z1341 90),(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2061,(zp false [17,51] [46] 0 1 (by decide)),Z2061,Z2061⟩,⟨Z2841,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2841,Z2841⟩⟩,⟨⟨Z594,(R (R (R (zp true [7,19] [32] 0 1 (by decide)) u8 8) u72 72) u84 84),Z594,Z594⟩,⟨Z1503,(zp true [14,37,55] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u124 Z2983 124),(zp false [20,23,27] [] 0 0 (by decide)),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z981,(zp true [26,61] [32] 0 1 (by decide)),Z981,Z981⟩,⟨(R u16 Z1637 16),(zp true [22,28,31] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,18,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨(R Z3206 u94 94),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 23 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1186,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),Z1186,Z1186⟩,⟨bk109.1.1.2.1.2,(R (zp true [41,61,62] [] 0 0 (by decide)) u127 127),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2731,(zp false [6,53,54] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R Z348 u72 72),(zb 51 2 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1368,(zp true [11,37,38] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨(R Z2099 u72 72),(zp false [18,51] [46] 0 1 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2859,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1573,(R (zp true [19,22,31] [] 0 0 (by decide)) u84 84),Z1573,Z1573⟩,⟨bk109.1.2.2.2.2.1,(zp false [30,39] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u124 Z3079 124),(zp false [20,27,63] [] 0 0 (by decide)),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z1000,(zp true [47,61] [32] 0 1 (by decide)),Z1000,Z1000⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [22,47,55] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.1.1.1.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3273,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3273,Z3273⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 30 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u22 Z1203 22),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u70 Z1982 70),(zp false [3,39] [46] 0 1 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2774,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z2774,Z2774⟩⟩,⟨⟨(R u78 Z486 78),(zb 55 4 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1403,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1403,Z1403⟩,⟨Z2202,(zp false [20,51] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z2879,(zp false [18,20,27] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R (zp true [7,62] [32] 0 0 (by decide)) u8 8) u72 72) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1590,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z1590,Z1590⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,6,20] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R u124 Z3100 124),(zp false [20,53,63] [] 0 0 (by decide)),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z1090 u86 86),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u72 72),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1772,(R (zp true [26,61,62] [] 0 0 (by decide)) u127 127),Z1772,Z1772⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨(R Z3314 u127 127),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(zb 37 1 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2026,(zp false [6,54] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨Z2810,(zp false [17,20,27] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 62 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u90 Z1442 90),(zp true [14,26,47] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk107.1.2.2.1.1,(zp false [23,53] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2916,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,31] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1620 u127 127),(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,17,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3158,(zp false [23,30,33] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨(R u22 (R Z1121 u6 6) 22),(R (R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u22 (R Z1121 u6 6) 22),(R u22 (R Z1121 u6 6) 22)⟩,⟨Z1837,(zp true [31,37,47] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 18 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1173,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u72 72),Z1173,Z1173⟩,⟨Z1883,(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),Z1883,Z1883⟩,⟨bk49.2.2.1.1.2.2,(zp false [6,20,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z320,(zb 47 0 (by decide)),Z320,Z320⟩,⟨(R u90 Z1348 90),(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2076,(zp false [17,54] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2846,(zp false [17,27,39] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z611,(R (R (zp true [7,26] [16] 1 0 (by decide)) u8 8) u72 72),Z611,Z611⟩,⟨Z1509,(zp true [14,38,61] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨(R u124 (R u90 Z2987 90) 124),(zp false [20,23,51] [] 0 0 (by decide)),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R Z986 u84 84),(zp true [31,61] [32] 0 1 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u16 Z1642 16),(zp true [22,28,55] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,20,27] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R Z3210 u94 94),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 24 3 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1190,(R (R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1190,Z1190⟩,⟨Z1943,(R (zp true [55,61,62] [] 0 0 (by decide)) u127 127),Z1943,Z1943⟩,⟨(R u22 Z2744 22),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R u22 Z2744 22),(R u22 Z2744 22)⟩⟩,⟨⟨Z406,(zb 53 1 (by decide)),Z406,Z406⟩,⟨Z1378,(zp true [11,38,47] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp false [20,23] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z2866,(zp false [17,33,39] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1578,(R (zp true [19,22,41] [] 0 0 (by decide)) u84 84),Z1578,Z1578⟩,⟨bk109.2.1.1.2.1,(zp false [39,53] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u124 Z3087 124),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z1004,(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),Z1004,Z1004⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [22,55,62] [] 0 0 (by decide)) u127 127),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3280,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3280,Z3280⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 31 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1210,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z1210,Z1210⟩,⟨(R u70 Z1987 70),(zp false [3,63] [46] 0 1 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2783 u86 86),(zp false [9,51,53] [] 0 0 (by decide)),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zb 57 3 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1410,(R (R (zp true [14,19,62] [] 0 0 (by decide)) u84 84) u127 127),Z1410,Z1410⟩,⟨Z2206,(zp false [20,54] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z2883,(zp false [18,23,27] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨(R u16 Z783 16),(zp true [11,22] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1594,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1594,Z1594⟩,⟨bk109.2.2.1.1.1,(zp false [3,6,51] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R u124 Z3104 124),(zp false [23,27,30] [] 0 0 (by decide)),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u22 Z1096 22),(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1780,(zp true [28,38,61] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3321,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(zb 38 1 (by decide)),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R Z1278 u26 26),(R (R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2044,(zp false [17,18] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨Z2816,(zp false [17,20,51] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 62 3 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u124 Z1449 124),(zp true [14,28,38] [] 0 0 (by decide)),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨bk107.1.2.1.2.2.2,(zp false [23,63] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2942,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z907 u26 26),(zp true [14,61] [16] 1 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1624 u127 127),(R (R (zp true [19,38,62] [] 0 0 (by decide)) u84 84) u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,17,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3176,(zp false [23,33,63] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z1152,(R (R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1152,Z1152⟩,⟨Z1849,(zp true [31,38,47] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2628,(zp false [3,51,63] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 9 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
