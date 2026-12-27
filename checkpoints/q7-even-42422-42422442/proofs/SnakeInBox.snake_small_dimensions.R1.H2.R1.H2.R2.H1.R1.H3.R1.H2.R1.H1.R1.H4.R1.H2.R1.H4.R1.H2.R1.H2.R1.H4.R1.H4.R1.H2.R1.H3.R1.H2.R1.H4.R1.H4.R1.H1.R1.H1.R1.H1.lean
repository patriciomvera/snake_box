import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s36603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389533793) (lf 1044957721445335096) (lf 57349)) (node (lf 106113677861009) (lf 927848738104918074) (lf 882806686598266936) (lf 106113677861009)) (node (lf 869299194036617376) (lf 864785697058848798) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510321745) (lf 900825486644019264) (lf 6510321745) (lf 6510321745))) (node (node (lf 79791760605869320014209030) (lf 3211569) (lf 6789167505832317108232) (lf 79791760605869320014209030)) (node (lf 130304007577771) (lf 13087260792) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302231115) (lf 102266124582952) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 1008918475173527628) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225023082331250696) (lf 3514795) (lf 747678906030800916) (lf 1225023082331250696)) (node (lf 16308986035) (lf 9298059812248247402512) (lf 16308986035) (lf 16308986035)) (node (lf 101553901350691461298454544) (lf 123153758814248) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9298240007367613317292) (lf 1062972116733624328) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10330573011789929414664) (lf 878307490654584856) (lf 1044949473497514064) (lf 10330573011789929414664)) (node (lf 12953526425) (lf 8855256894083166552088) (lf 12953526425) (lf 12953526425)) (node (lf 1777753) (lf 8855274924974350483510) (lf 1777753) (lf 1777753)) (node (lf 68727597867093) (lf 1071979317867429924) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1597575) (lf 3350935) (lf 1004417078864248894) (lf 1597575)) (node (lf 10773348921001831055364) (lf 1008913531800387648) (lf 1071971067906097212) (lf 10773348921001831055364)) (node (lf 97926681115943859833552900) (lf 7084387480700872769566) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 8265096213702441074752) (lf 1925349) (lf 1925349))) (node (node (lf 1269899) (lf 3195197) (lf 8781478916191355863048) (lf 1269899)) (node (lf 12819243151) (lf 8855148803294062952464) (lf 12819243151) (lf 12819243151)) (node (lf 15906480331) (lf 100063611633704) (lf 15906480331) (lf 15906480331)) (node (lf 132506789404873) (lf 1135020364117508174) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114910844690577) (lf 3211631) (lf 792724804620124198) (lf 114910844690577)) (node (lf 134152768077988) (lf 954842293893496848) (lf 134152768077988) (lf 134152768077988)) (node (lf 123709085524113) (lf 900822191598796858) (lf 123709085524113) (lf 123709085524113)) (node (lf 1974385) (lf 1062972117136277518) (lf 1974385) (lf 1974385))) (node (node (lf 7969822190145161576596) (lf 878307491057238046) (lf 855774093315112996) (lf 7969822190145161576596)) (node (lf 855786745484361882) (lf 7600923333064909127704) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564270233) (lf 8855392018564662329398) (lf 14564270233) (lf 14564270233)) (node (lf 8121147497) (lf 950356289807319082) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1220741) (lf 3293461) (lf 720654014831771656) (lf 1220741)) (node (lf 31338833174565) (lf 109962102554696) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512007) (lf 9298023791147809767454) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 8265060189303468556360) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758734481) (lf 3457353) (lf 8781587002582412951560) (lf 13758734481)) (node (lf 1071961176731369614) (lf 79173293244432) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100949364644899552838074382) (lf 1008911876090232872) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726059) (lf 1135030259722158176) (lf 15906726059) (lf 15906726059))) (node (node (lf 1243039678253408260) (lf 3506553) (lf 801737501433020464) (lf 1243039678253408260)) (node (lf 135802505339063) (lf 7084261376612771282968) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327672045589) (lf 109962706485320) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129722499121) (lf 122606553661476) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12550627467) (lf 112161125400616) (lf 936839987327369254) (lf 12550627467)) (node (lf 69823350956087) (lf 918817895323631640) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728715) (lf 8855301948771138011194) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 1062972119015325738) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134610055) (lf 3227941) (lf 936836692550746120) (lf 10134610055)) (node (lf 57728186064937) (lf 1080980471888609364) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595147913) (lf 8265096195010743402526) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 1080973870188331080) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124955787) (lf 3473749) (lf 765690006005432334) (lf 113810124955787)) (node (lf 12953460881) (lf 837748703984304144) (lf 12953460881) (lf 12953460881)) (node (lf 62127843434569) (lf 112158239719464) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127639757) (lf 1004396184519131144) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1677910023) (lf 878307490117713936) (lf 1071954578587369522) (lf 1677910023)) (node (lf 35737953558569) (lf 1080947480969150488) (lf 35737953558569) (lf 35737953558569)) (node (lf 581655) (lf 1080980470345105492) (lf 581655) (lf 581655)) (node (lf 1085498367919587504) (lf 129757338665068) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8191210140627843104910) (lf 131954482970736) (lf 855780690384879664) (lf 8191210140627843104910)) (node (lf 864796144299327646) (lf 1134990677303558168) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843421) (lf 954865383637680186) (lf 1843421) (lf 1843421)) (node (lf 8523800687) (lf 1071979318672736304) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 90119) (lf 8121098305) (lf 122608297689148) (lf 90119)) (node (lf 303139) (lf 102265521111098) (lf 1071957873766400056) (lf 303139)) (node (lf 869299194036617376) (lf 1008900885134966814) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8302034753247350751392) (lf 7822338327135587500096) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 110511187435657) (lf 3162419) (lf 792708305234821128) (lf 110511187435657)) (node (lf 11879686309) (lf 7084234350616960499728) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 113261241024552) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 1135019264605880396) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 88520417992841) (lf 3342691) (lf 936830091722719252) (lf 88520417992841)) (node (lf 8929061901273685835922) (lf 8855355968876922372112) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178595533) (lf 138546787581992) (lf 132505178595533) (lf 132505178595533)) (node (lf 110621361578709332567834702) (lf 1004392886386851854) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 88520954929289) (lf 954870333587488792) (lf 1071984265401319528) (lf 88520954929289)) (node (lf 34638710399019) (lf 7084387477402337886232) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385241) (lf 8855301946572114755638) (lf 5973385241) (lf 5973385241)) (node (lf 139104664576213) (lf 1004399485067329574) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 1099000917376532542) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 107215269593152) (lf 1099005860212703292) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 8264979101420431556638) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 8855446067257749012544) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3162431) (lf 936823494652952584) (lf 11476787339)) (node (lf 11476983951) (lf 94567663992848) (lf 11476983951) (lf 11476983951)) (node (lf 14832738501) (lf 900822184887795752) (lf 14832738501) (lf 14832738501)) (node (lf 1080992019110461640) (lf 1008922872817385556) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10134659219) (lf 3342703) (lf 882796797167697958) (lf 10134659219)) (node (lf 1499191) (lf 1008885489422041104) (lf 1499191) (lf 1499191)) (node (lf 8265082710607389065360) (lf 102266125140026) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856946225) (lf 1004393986301149204) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269787) (lf 954870333990141982) (lf 1062939679261163556) (lf 1269787)) (node (lf 1126002723126591642) (lf 9298023787849274884120) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761883) (lf 9298167919530025418806) (lf 761883) (lf 761883)) (node (lf 8121032761) (lf 1004403883382341674) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13221666949) (lf 3424537) (lf 6789068426640514777096) (lf 13221666949)) (node (lf 26940786663433) (lf 112163273244748) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 900806794946347038) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 8265069196502723313736) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891648376964) (lf 3440973) (lf 738678309348737038) (lf 918828891648376964)) (node (lf 35737416572945) (lf 1008900884195442704) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405532717199) (lf 105561572507688) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 131949852033136) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295408787) (lf 3416479) (lf 882802294725836848) (lf 14295408787)) (node (lf 105015642841239) (lf 711652312061558808) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632852) (lf 1008918478260535372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7583965233) (lf 116010289201200) (lf 7583965233) (lf 7583965233))) (node (node (lf 1810593) (lf 116559171977256) (lf 1098969576328626214) (lf 1810593)) (node (lf 69823216705567) (lf 8265096191712208519192) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 8855337977568157040698) (lf 1663131) (lf 1663131)) (node (lf 8389500989) (lf 1099000916034355242) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 13356032135) (lf 3162407) (lf 1098966279136378888) (lf 13356032135)) (node (lf 1342104577679573002) (lf 1080987068958376032) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 128106595131529) (lf 954849990877544478) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 7822347340931912024140) (lf 7449944167) (lf 7449944167))) (node (node (lf 13892837519) (lf 3473751) (lf 855761998687207438) (lf 13892837519)) (node (lf 132504104607917) (lf 7822284257551779889168) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434513) (lf 1080977167783411752) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057823917) (lf 950360685572194312) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671562903) (lf 1080971122617221136) (lf 1062950677867495480) (lf 10671562903)) (node (lf 66524279136297) (lf 819749700382408728) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777863) (lf 1080987067414872160) (lf 1777863) (lf 1777863)) (node (lf 1085497268139327664) (lf 950352990869733412) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12953329823) (lf 13087637624) (lf 1062946276330930224) (lf 12953329823)) (node (lf 4362592317) (lf 819741997224230942) (lf 4362592317) (lf 4362592317)) (node (lf 16980353229) (lf 1008908579568877626) (lf 16980353229) (lf 16980353229)) (node (lf 8523849841) (lf 1004407182454145074) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 127557509644348) (lf 1106053)) (node (lf 1351843) (lf 107214866989114) (lf 1071961172301299772) (lf 1351843)) (node (lf 1630403) (lf 6863008537417445982238) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 9298077853035035983936) (lf 843877) (lf 843877))) (node (node (lf 900803497552822404) (lf 3359031) (lf 801715504489578504) (lf 900803497552822404)) (node (lf 1062946280693907620) (lf 684626316250775568) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114947140) (lf 11543707688) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129453998121) (lf 9298113889528636407886) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10805715081) (lf 3342697) (lf 765702107344224292) (lf 10805715081)) (node (lf 12013838485) (lf 7822347307946563190800) (lf 12013838485) (lf 12013838485)) (node (lf 123709085573265) (lf 864791195556511798) (lf 123709085573265) (lf 123709085573265)) (node (lf 13503584177088541540430) (lf 1004399483456716814) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 101715631349909) (lf 107212585238552) (lf 6789149506826970382372) (lf 101715631349909)) (node (lf 34638576115755) (lf 7822257240352062128152) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901705) (lf 900819989085880374) (lf 8120901705) (lf 8120901705)) (node (lf 16980549861) (lf 122606687060006) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4630585349) (lf 3375377) (lf 1044957723055947856) (lf 4630585349)) (node (lf 10847144904496058220550) (lf 918844288233209928) (lf 8707908152260916215888) (lf 10847144904496058220550)) (node (lf 8412670170696942895236) (lf 837756400565698590) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 1080969471739166784) (lf 1925315) (lf 1925315))) (node (node (lf 11611021451) (lf 3195205) (lf 1098953083654209544) (lf 11611021451)) (node (lf 16040419471) (lf 900799095143464976) (lf 16040419471) (lf 16040419471)) (node (lf 1695823) (lf 1080966172666970152) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 9298239993616737894484) (lf 1925227) (lf 1925227))) (node (node (lf 12013756563) (lf 3228021) (lf 1098969579281874982) (lf 12013756563)) (node (lf 34638307680295) (lf 9298239956233342550032) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855446076609772716176) (lf 954868685662224448) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584211025) (lf 1004403881905946644) (lf 7584211025) (lf 7584211025))) (node (node (lf 1302683) (lf 107212987891742) (lf 792724797909237798) (lf 1302683)) (node (lf 1423205656265465914) (lf 8855337958876459368472) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1827037) (lf 1080963974583681078) (lf 1827037) (lf 1827037)) (node (lf 8389615675) (lf 1004407181917274154) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 747685508200841224) (lf 2617319431)) (node (lf 57727112241161) (lf 954876383787122766) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 8265060166213724373022) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 8855392028460266979400) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789811215) (lf 3440975) (lf 828750301896310798) (lf 43432789811215)) (node (lf 1369129474381381648) (lf 6863008529720864587792) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8781650092566125265038) (lf 1008916274136809512) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930637) (lf 122607358337072) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14295441557) (lf 3539327) (lf 1071953479075741744) (lf 14295441557)) (node (lf 135802505322663) (lf 819738698689347608) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 112161729790028) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 116010826072120) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960982613777399830) (lf 131954482479144) (lf 1044928579018129450) (lf 10551960982613777399830)) (node (lf 12953575611) (lf 954846692342661144) (lf 12953575611) (lf 12953575611)) (node (lf 6510321741) (lf 8855355991966666555450) (lf 6510321741) (lf 6510321741)) (node (lf 139105067245805) (lf 116010288382000) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 40133852209157) (lf 3326247) (lf 738665109706276872) (lf 40133852209157)) (node (lf 10994736881380117200906) (lf 123158389571680) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107668906121) (lf 1008893186406088734) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927751) (lf 927853681880711244) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361898505) (lf 3440987) (lf 1062927584633257998) (lf 44531361898505)) (node (lf 11289668611578869858322) (lf 9298023783451228373008) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 62128917192781) (lf 1008922871206674472) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590605) (lf 122604673794056) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546503) (lf 107212048367632) (lf 114359947362364) (lf 10671546503)) (node (lf 66524816023577) (lf 954857689203769368) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728663) (lf 131952939040880) (lf 1728663) (lf 1728663)) (node (lf 16577896691) (lf 1004403882979688484) (lf 16577896691) (lf 16577896691))) (node (node (lf 123705863954577) (lf 927848737836482614) (lf 8707800048277673082928) (lf 123705863954577)) (node (lf 35738222010417) (lf 918821190502776862) (lf 35738222010417) (lf 35738222010417)) (node (lf 794719) (lf 1135009369001230394) (lf 794719) (lf 794719)) (node (lf 8523817057) (lf 1071979318806954034) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 130856849883196) (lf 1597573)) (node (lf 1351717) (lf 918839888039215168) (lf 1062957271447273532) (lf 1351717)) (node (lf 55531042086981) (lf 8855256897381701435422) (lf 55531042086981) (lf 55531042086981)) (node (lf 942183) (lf 8855365002464456196160) (lf 942183) (lf 942183))) (node (node (lf 2885804043) (lf 3211577) (lf 7231952413996934955016) (lf 2885804043)) (node (lf 16040468651) (lf 6862900443329807499280) (lf 16040468651) (lf 16040468651)) (node (lf 12249124504285601153092) (lf 864791188308672552) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 108807456308923179341512744) (lf 1008919574685155406) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14027071633) (lf 3260781) (lf 90170691387428) (lf 14027071633)) (node (lf 16443187365) (lf 9298086833846011674640) (lf 16443187365) (lf 16443187365)) (node (lf 132506252353741) (lf 1008906383632629814) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 1004407180038225934) (lf 16175194343) (lf 16175194343))) (node (node (lf 119309428072601) (lf 107212585287704) (lf 792723698397610020) (lf 119309428072601)) (node (lf 138001528610995) (lf 9297996766251510611992) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368585) (lf 918834387998048310) (lf 14564368585) (lf 14564368585)) (node (lf 8121147447) (lf 1044957720237375526) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1122437) (lf 3178773) (lf 1071984269629177960) (lf 1122437)) (node (lf 15503646887) (lf 109959216431139) (lf 15503646887) (lf 15503646887)) (node (lf 6912811079) (lf 7822284265248361283614) (lf 6912811079) (lf 6912811079)) (node (lf 8929278100447367282850) (lf 105561572966464) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1187973) (lf 3342661) (lf 8560172030501967134728) (lf 1187973)) (node (lf 16040583311) (lf 1008885487810969616) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929465414) (lf 900825483422728232) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7181262891) (lf 1135023662786642004) (lf 7181262891) (lf 7181262891))) (node (node (lf 46730922074117) (lf 3252619) (lf 93469226270762) (lf 46730922074117)) (node (lf 105015777091763) (lf 1134986279391297552) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728707) (lf 105564660023360) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 1004417076045676564) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671579283) (lf 107214866432040) (lf 8560118003799113007142) (lf 10671579283)) (node (lf 35738356244535) (lf 7822338305145354944536) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 7379562422871689527354) (lf 1810587) (lf 1810587)) (node (lf 16980598971) (lf 1004417077522071594) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 828750301493657608) (lf 9597689991)) (node (lf 31338833158153) (lf 1135020368882270286) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485861384) (lf 918821193858514974) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 1008916275747618888) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365063) (lf 3293521) (lf 1044923084010487822) (lf 87420906365063)) (node (lf 11216124835161333628944) (lf 819734305474789392) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 53331750412365) (lf 109959619084328) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429788191944845590604) (lf 122606285029384) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1745045) (lf 107212047712272) (lf 855781796473192498) (lf 1745045)) (node (lf 9076626847213796245654) (lf 918817891967893528) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729111) (lf 113261241368654) (lf 729111) (lf 729111)) (node (lf 132507057856689) (lf 122608298491966) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 105014166282383) (lf 13087260712) (lf 828759092486406192) (lf 105014166282383)) (node (lf 12953575583) (lf 1008889887871205400) (lf 12953575583) (lf 12953575583)) (node (lf 8389369933) (lf 927843785873408058) (lf 8389369933) (lf 8389369933)) (node (lf 139105000063196) (lf 1004410480854859824) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 40134926082057) (lf 3260715) (lf 6789149491433807593480) (lf 40134926082057)) (node (lf 12550758539) (lf 131954482593904) (lf 12550758539) (lf 12550758539)) (node (lf 8560262138234951729288) (lf 1134993975838441502) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577798375) (lf 9298113888429124780108) (lf 16577798375) (lf 16577798375))) (node (node (lf 1225023080250851336) (lf 3375457) (lf 792721505279934484) (lf 1225023080250851336)) (node (lf 12550856883) (lf 7822320286348798918672) (lf 12550856883) (lf 12550856883)) (node (lf 53331750363153) (lf 116556688949288) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167084) (lf 950373879711924232) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1253401) (lf 107212048416784) (lf 134151156957244) (lf 1253401)) (node (lf 11511308769138242289688) (lf 1135001674298916888) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 2023623) (lf 11543756920) (lf 2023623) (lf 2023623)) (node (lf 16577880243) (lf 1004410480049553444) (lf 16577880243) (lf 16577880243))) (node (node (lf 15100813465) (lf 107214598553654) (lf 8781713125362212110384) (lf 15100813465)) (node (lf 106115691389105) (lf 86869471985694) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843423) (lf 7600959383852160712768) (lf 1843423) (lf 1843423)) (node (lf 8523620417) (lf 1004407182856798264) (lf 8523620417) (lf 8523620417)))))) (node (node (node (node (node (lf 90117) (lf 8389533761) (lf 1062972119954849848) (lf 90117)) (node (lf 123708011454617) (lf 954870335869190202) (lf 936849882932019256) (lf 123708011454617)) (node (lf 106115624272048) (lf 900814494077878302) (lf 106115624272048) (lf 106115624272048)) (node (lf 12986944728738600517712) (lf 9298059838636526469184) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760605869320014209028) (lf 3244337) (lf 765686707470549000) (lf 79791760605869320014209028)) (node (lf 11611234469) (lf 138549404876924) (lf 11611234469) (lf 11611234469)) (node (lf 13893214411) (lf 105564659515432) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 1080976068808933452) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956873) (lf 3539297) (lf 792714902304587796) (lf 9731956873)) (node (lf 102816619585683) (lf 900799098767605776) (lf 102816619585683) (lf 102816619585683)) (node (lf 101553901350691461164236816) (lf 131949449314344) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1957999) (lf 1071979315988381704) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028832560988180) (lf 900827138058944536) (lf 1071971071261786192) (lf 10330573028832560988180)) (node (lf 105565532897432) (lf 819738703118647320) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510288981) (lf 837769594302578742) (lf 6510288981) (lf 6510288981)) (node (lf 13724936103172250681444) (lf 1099000915631702052) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 1204363) (lf 3547567) (lf 1044957721847988286) (lf 1204363)) (node (lf 1315106069256880132) (lf 1080969474624847936) (lf 1098992666072973372) (lf 1315106069256880132)) (node (lf 117111747322053) (lf 7379535385880762466334) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 954868682172563520) (lf 1990885) (lf 1990885))) (node (node (lf 1400971) (lf 3244349) (lf 9002839845076273135624) (lf 1400971)) (node (lf 16040583345) (lf 711647914015047696) (lf 16040583345) (lf 16040583345)) (node (lf 130306155323589) (lf 1135007169977434152) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388489) (lf 113258154360910) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7674638256168252850312) (lf 3244399) (lf 801732003874881574) (lf 7674638256168252850312)) (node (lf 134152768077972) (lf 9298113855443775946768) (lf 134152768077972) (lf 134152768077972)) (node (lf 132505178546321) (lf 1008908582655885370) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946281) (lf 1071979316391034894) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7969822186296669536392) (lf 900827138461597726) (lf 882795691481989156) (lf 7969822186296669536392)) (node (lf 1126004372998078634) (lf 7822284261949826400280) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008925627771322520) (lf 954863184614424630) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 8121131113) (lf 1004399485335765034) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1351813) (lf 3326229) (lf 6789041405042750504968) (lf 1351813)) (node (lf 22542605918217) (lf 109964250038344) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 864777998329970718) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 8855355999663247949896) (lf 7047258149) (lf 7047258149))) (node (node (lf 1417349) (lf 3539273) (lf 9002947931467330224136) (lf 1417349)) (node (lf 1071961176731336846) (lf 864785696119324688) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 131405666967755) (lf 1080969471201902632) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846282987) (lf 123153759010912) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268876947) (lf 3539321) (lf 828759099197292592) (lf 10268876947)) (node (lf 101717107859607) (lf 7379409281792660979736) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 1135017068803883080) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161873) (lf 122606687879206) (lf 7584161873) (lf 7584161873))) (node (node (lf 1319067) (lf 112163272884264) (lf 1044926379994873894) (lf 1319067)) (node (lf 69823350956063) (lf 927825094175735832) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 864793391090106426) (lf 2056403) (lf 2056403)) (node (lf 68727732019261) (lf 1071972721200316458) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 11208351879) (lf 3260709) (lf 1044923083607834632) (lf 11208351879)) (node (lf 57727649128457) (lf 116559172272212) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 8855392005370522796062) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1135017065582624840) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480967) (lf 3539285) (lf 792711603769704462) (lf 10671480967)) (node (lf 16174817457) (lf 7379562399781945344016) (lf 16174817457) (lf 16174817457)) (node (lf 44535523123217) (lf 1135019264605519912) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127639725) (lf 1004399483054063624) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3691192343) (lf 900827137522073616) (lf 101165807665208) (lf 3691192343)) (node (lf 35737953558553) (lf 83570937102360) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 116559776251988) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8892402629997261095088) (lf 130856850292846) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8191210140627843072142) (lf 11543707683) (lf 882802288551755824) (lf 8191210140627843072142)) (node (lf 1581121) (lf 83571340410904) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 8855446063959214129210) (lf 14832804045) (lf 14832804045)) (node (lf 8523735103) (lf 1099000916437008432) (lf 8523735103) (lf 8523735103))))) (node (node (node (node (lf 155655) (lf 8120967233) (lf 116011630624828) (lf 155655)) (node (lf 319523) (lf 107214866939962) (lf 882809985133166652) (lf 319523)) (node (lf 106115221553312) (lf 1080958479173025822) (lf 106115221553312) (lf 106115221553312)) (node (lf 1013431976714764448) (lf 8265060184905422045248) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 684626317392527492) (lf 3195187) (lf 7674638242969750470664) (lf 684626317392527492)) (node (lf 130304007577765) (lf 7822104113566684741648) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 116559775957032) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908841) (lf 112158642733132) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015049) (lf 3178857) (lf 1044916484390223892) (lf 97316511015049)) (node (lf 12416606373) (lf 918813496874467344) (lf 12416606373) (lf 12416606373)) (node (lf 123709085573321) (lf 8456699944) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503584177088541573222) (lf 1004393985898496014) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 101715631349911) (lf 1008913529116033048) (lf 1099005863165591656) (lf 101715631349911)) (node (lf 33539064487979) (lf 7379535382582227583000) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288969) (lf 864791192066850870) (lf 6510288969) (lf 6510288969)) (node (lf 16980549875) (lf 1004400584578973734) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1089541) (lf 3293449) (lf 1004417079266902084) (lf 1089541)) (node (lf 1368103) (lf 1135014321366990912) (lf 1071986461069115452) (lf 1368103)) (node (lf 8412670172896167502018) (lf 8855274911780210950174) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1008911877701107776) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3211583) (lf 1044909887320457224) (lf 13624270987)) (node (lf 16040419495) (lf 819734300642836496) (lf 16040419495) (lf 16040419495)) (node (lf 15906480325) (lf 918836583665713192) (lf 15906480325) (lf 15906480325)) (node (lf 128108541542600) (lf 9298167936022699835476) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10403094675) (lf 3482023) (lf 936839992696242214) (lf 10403094675)) (node (lf 34638441930803) (lf 9298167898639304491024) (lf 34638441930803) (lf 34638441930803)) (node (lf 8855378520966094717072) (lf 900825490133680192) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584211049) (lf 950352989795991572) (lf 7584211049) (lf 7584211049))) (node (node (lf 3959676955) (lf 1008895937332641822) (lf 1071946878650122276) (lf 3959676955)) (node (lf 68723839311931) (lf 864774699795087384) (lf 68723839311931) (lf 68723839311931)) (node (lf 679963) (lf 1008906380545622070) (lf 679963) (lf 679963)) (node (lf 113643491687329514818043960) (lf 116009885728810) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13221798021) (lf 3473689) (lf 666607515668217864) (lf 13221798021)) (node (lf 57727649128487) (lf 1135019269370642508) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874309) (lf 9298059819944828796958) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 8855365006862502707272) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3457357) (lf 765699907113009166) (lf 1171471)) (node (lf 62126769446953) (lf 1080958478233501712) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092566125297862) (lf 918844280247222312) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 1135039055949430896) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295408787) (lf 3383707) (lf 936845490254381104) (lf 14295408787)) (node (lf 135802505322675) (lf 9297870665461944008728) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704470204565) (lf 1080976072298594380) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 122607358967856) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120957017735316) (lf 116561319460904) (lf 792726996932493354) (lf 120957017735316)) (node (lf 69823216672799) (lf 8855392002071987912728) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056347) (lf 900822188109135930) (lf 2056347) (lf 2056347)) (node (lf 8389369917) (lf 1004400585250062384) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 7305658333200028598407) (lf 3211559) (lf 6125057697579801018376) (lf 7305658333200028598407)) (node (lf 1342130966965346338) (lf 123156242038880) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 128107668971721) (lf 8855446048566051340318) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986815079) (lf 8265069198701746569292) (lf 7986815079) (lf 7986815079))) (node (node (lf 7600770206283894702214) (lf 3539287) (lf 882783596854083598) (lf 7600770206283894702214)) (node (lf 132504104607889) (lf 8265006115321614434320) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750395977) (lf 113257751363624) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091597) (lf 828737104602660872) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12282175639) (lf 79172890550288) (lf 1071957877122252856) (lf 12282175639)) (node (lf 66524279136281) (lf 864785696656195608) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023641) (lf 123156846018656) (lf 2023641) (lf 2023641)) (node (lf 1990771) (lf 1004396186398179364) (lf 1990771) (lf 1990771))) (node (node (lf 15100813471) (lf 138551552737404) (lf 1071953475719888944) (lf 15100813471)) (node (lf 35738356228145) (lf 837756396002148382) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810637) (lf 1080966173204283450) (lf 1810637) (lf 1810637)) (node (lf 8523849825) (lf 1004410480989077554) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 127558314950716) (lf 1138821)) (node (lf 1368227) (lf 900825483422728227) (lf 1098982770468175932) (lf 1368227)) (node (lf 1663171) (lf 7084369466302363254814) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 918839885556187200) (lf 876645) (lf 876645))) (node (node (lf 900803498022609030) (lf 3408183) (lf 7674647250169005228040) (lf 900803498022609030)) (node (lf 11879669927) (lf 9297843639466133225488) (lf 11879669927) (lf 11879669927)) (node (lf 12249052440094493458500) (lf 138550008840232) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 66527500509225) (lf 954876379156611150) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11879456905) (lf 3178861) (lf 792723705108496420) (lf 11879456905)) (node (lf 16443138213) (lf 8265069165716397735952) (lf 16443138213) (lf 16443138213)) (node (lf 132505178595473) (lf 900819992575541302) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192090831) (lf 1004403881503293454) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 101715094446217) (lf 1134990677303123992) (lf 747687702123823140) (lf 101715094446217)) (node (lf 67624193450027) (lf 8264979098121896673304) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973286937) (lf 9298059833138968330294) (lf 5973286937) (lf 5973286937)) (node (lf 16980549845) (lf 1004407181648838694) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 2483200005) (lf 3440913) (lf 1062972121565462608) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 927851487487967304) (lf 8781695128555888640080) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 7379562407478526738462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 9298239982621621616704) (lf 1990851) (lf 1990851))) (node (node (lf 1417355) (lf 3227973) (lf 7674701293364533772296) (lf 1417355)) (node (lf 12819161231) (lf 918813493921382416) (lf 12819161231) (lf 12819161231)) (node (lf 44535523139655) (lf 102262634922024) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449976939) (lf 1080980467258097748) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 792727003643379754) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 1080943083862753296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 1008911881190768704) (lf 1728595) (lf 1728595)) (node (lf 7584210993) (lf 116008409333780) (lf 7584210993) (lf 7584210993))) (node (node (lf 1269907) (lf 1135014319085289502) (lf 8560081975002093977638) (lf 1269907)) (node (lf 173731159187514) (lf 900803496411463704) (lf 173731159187514) (lf 173731159187514)) (node (lf 1810643) (lf 1135007169977974838) (lf 1810643) (lf 1810643)) (node (lf 8523833403) (lf 950367284923760682) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2617368583) (lf 3408159) (lf 765699906710355976) (lf 2617368583)) (node (lf 31339370061861) (lf 1008919579315667022) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485877828) (lf 8855355976573503766558) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 954873080219074632) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961593089371192508422) (lf 3457359) (lf 87970460172302) (lf 9961593089371192508422)) (node (lf 1369155863667154984) (lf 8264961079325340647440) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8781650092016033906830) (lf 1080973869248479272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314408036) (lf 1004380791356112904) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14295441557) (lf 3342721) (lf 1098975076840013872) (lf 14295441557)) (node (lf 7010591510958326464662) (lf 837753097467265048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 954876382243618894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 122607895838776) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613777399822) (lf 10939727912) (lf 1062942977796046890) (lf 10551960982613777399822)) (node (lf 106115691405471) (lf 8855446045267516456984) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389402717) (lf 918836586618650682) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054703836) (lf 122607358148656) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 22541666230281) (lf 3162411) (lf 7674584199774221926408) (lf 22541666230281)) (node (lf 12550774955) (lf 131954482544752) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769540) (lf 1080950780041494558) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 8265096220299510841420) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398543) (lf 3473755) (lf 1071934784022216718) (lf 44533509398543)) (node (lf 11289920815357227327522) (lf 864770301748576272) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53331750395921) (lf 1080980466318344232) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127590573) (lf 1004407179635572744) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12282224791) (lf 1135014318145765392) (lf 127554087092284) (lf 12282224791)) (node (lf 66524279021593) (lf 1008900884732313624) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827015) (lf 1135039059036438640) (lf 1827015) (lf 1827015)) (node (lf 16846332147) (lf 116009483075620) (lf 16846332147) (lf 16846332147))) (node (node (lf 123708011454623) (lf 1080963977066709046) (lf 8781587024572645507120) (lf 123708011454623)) (node (lf 4362575929) (lf 927828389891735582) (lf 4362575929) (lf 4362575929)) (node (lf 778319) (lf 102263038083130) (lf 778319) (lf 778319)) (node (lf 8523817025) (lf 1099000916571226162) (lf 8523817025) (lf 8523817025))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 134154579509308) (lf 1138823)) (node (lf 1315073083908046852) (lf 918841539252813888) (lf 1071964470836232252) (lf 1315073083908046852)) (node (lf 46734412128261) (lf 819742001653530654) (lf 46734412128261) (lf 46734412128261)) (node (lf 942187) (lf 927847084408291392) (lf 942187) (lf 942187))) (node (node (lf 2885902347) (lf 3227961) (lf 7674674271766769500168) (lf 2885902347)) (node (lf 12819243175) (lf 7084261372214724771856) (lf 12819243175) (lf 12819243175)) (node (lf 12249124504285802504260) (lf 918834384642424872) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 108807751456828358694338600) (lf 1080977168320561230) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14027202705) (lf 3309933) (lf 855774099891798052) (lf 14027202705)) (node (lf 16443187349) (lf 927820696531877904) (lf 16443187349) (lf 16443187349)) (node (lf 123709085556881) (lf 1080963977670688822) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194319) (lf 1004410478573158414) (lf 16175194319) (lf 16175194319))) (node (node (lf 119309428007049) (lf 107212987236382) (lf 8560081973902582349860) (lf 119309428007049)) (node (lf 105015911211163) (lf 837753102030815256) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 8265069186607118663734) (lf 14564368537) (lf 14564368537)) (node (lf 8523800631) (lf 1062972118746890278) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 10000343173) (lf 3195157) (lf 1099005867393450088) (lf 10000343173)) (node (lf 15503515783) (lf 109959216431171) (lf 15503515783) (lf 15503515783)) (node (lf 4899528711) (lf 8265006123018195828766) (lf 4899528711) (lf 4899528711)) (node (lf 1876069) (lf 1135012667670364224) (lf 1876069) (lf 1876069))) (node (node (lf 11611021445) (lf 3375433) (lf 9002893888271801679880) (lf 11611021445)) (node (lf 855780697633505422) (lf 1080943082922639376) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100948774286038799349235726) (lf 918839882200645672) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 1080987063925211232) (lf 16040960235) (lf 16040960235))) (node (node (lf 1243006692703223812) (lf 3424633) (lf 855777398426681386) (lf 1243006692703223812)) (node (lf 101717107957927) (lf 711652306692849688) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990867) (lf 954873083708735560) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 1044957719029415956) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671579275) (lf 107215269134376) (lf 9002839861568947552294) (lf 10671579275)) (node (lf 35738356244511) (lf 8855355973274968883224) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 7527136375461634375738) (lf 1827019) (lf 1827019)) (node (lf 16846315707) (lf 1044951123436044330) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10134560903) (lf 3522847) (lf 87970057519112) (lf 10134560903)) (node (lf 57728185999397) (lf 113260637438030) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147973) (lf 8265069173412979130398) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 9298167929425630068808) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731956871) (lf 3375445) (lf 1098966279539032078) (lf 9731956871)) (node (lf 12953460909) (lf 7084387473004291375120) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434573) (lf 927853678659469352) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429788193594314358860) (lf 1004392885984198664) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 14295408773) (lf 878304191582781456) (lf 936846589766008882) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 927825091356852248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680007) (lf 1135020367338766414) (lf 680007) (lf 680007)) (node (lf 132507057660081) (lf 122609506451536) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 105014031999119) (lf 112163273670732) (lf 8560118009296671146032) (lf 105014031999119)) (node (lf 12819325111) (lf 1080947481506611224) (lf 12819325111) (lf 12819325111)) (node (lf 15101305045) (lf 9298086856935755857978) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054703836) (lf 1004417077924724784) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 79790579942186610048679940) (lf 3309867) (lf 747672308961034248) (lf 79790579942186610048679940)) (node (lf 15772115115) (lf 138549404860536) (lf 15772115115) (lf 15772115115)) (node (lf 8560262142083443769480) (lf 86869875294238) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257863) (lf 954875279644983372) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389090457605750792) (lf 3408225) (lf 87970862825492) (lf 10035389090457605750792)) (node (lf 12282388627) (lf 8265042144118633463824) (lf 12282388627) (lf 12282388627)) (node (lf 62127843385361) (lf 1080987063388209192) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855504637150434525356) (lf 936823495659749384) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13745439023113) (lf 878288798956634136) (lf 1044939577892864062) (lf 13745439023113)) (node (lf 12953526455) (lf 94568201568280) (lf 12953526455) (lf 12953526455)) (node (lf 1630359) (lf 138550008856700) (lf 1630359) (lf 1630359)) (node (lf 16846315699) (lf 1004417077119418404) (lf 16846315699) (lf 16846315699))) (node (node (lf 12953329809) (lf 878307492936286266) (lf 1062947375842558002) (lf 12953329809)) (node (lf 106115691389089) (lf 1134993975837786142) (lf 106115691389089) (lf 106115691389089)) (node (lf 1827023) (lf 7822320312737077985344) (lf 1827023) (lf 1827023)) (node (lf 8389599345) (lf 1004410481391730744) (lf 8389599345) (lf 8389599345)))))) (node (node (node (node (node (lf 155653) (lf 8389402689) (lf 1071979319209607224) (lf 155653)) (node (lf 123708011454609) (lf 1008913531397734458) (lf 1044936275599523896) (lf 123708011454609)) (node (lf 106115624272032) (lf 927836091842150430) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709622460577) (lf 900825487046672448) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 110510650499207) (lf 3260721) (lf 7674611221371986198536) (lf 110510650499207)) (node (lf 130303739125925) (lf 138551552360572) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772278987) (lf 109962706092072) (lf 15772278987) (lf 15772278987)) (node (lf 16577781927) (lf 9298239989218691383372) (lf 16577781927) (lf 16577781927))) (node (node (lf 10805715087) (lf 3162467) (lf 855765297222090772) (lf 10805715087)) (node (lf 133603213631667) (lf 7600977371862391160848) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858317001) (lf 1135039055815114792) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574799) (lf 1099000913752653832) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10330573028832560988168) (lf 918841536568459288) (lf 1098992669026058320) (lf 10330573028832560988168)) (node (lf 1531963) (lf 9297978751853001097240) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 9297996782744185028662) (lf 5973385289) (lf 5973385289)) (node (lf 13724936101522781798484) (lf 950352991003951142) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1597579) (lf 3383707) (lf 1062972120357503038) (lf 1597579)) (node (lf 11611185285) (lf 1080971125838446656) (lf 1062977062656868412) (lf 11611185285)) (node (lf 125907840344261) (lf 7527109338470707314718) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 9298113881832055013440) (lf 1876163) (lf 1876163))) (node (node (lf 1663115) (lf 3277117) (lf 855758700152324104) (lf 1663115)) (node (lf 16040468623) (lf 9297870661063897497616) (lf 16040468623) (lf 16040468623)) (node (lf 14027432133) (lf 100064014286888) (lf 14027432133) (lf 14027432133)) (node (lf 1080992019110461640) (lf 1135020364251758670) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1204243) (lf 3260783) (lf 828753601639153702) (lf 1204243)) (node (lf 134152365310100) (lf 954842294296150032) (lf 134152365310100) (lf 134152365310100)) (node (lf 132506252353681) (lf 1080966176693944378) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211053) (lf 122606285127700) (lf 7584211053) (lf 7584211053))) (node (node (lf 7969822190145161576584) (lf 918841536971112478) (lf 936838887815741476) (lf 7969822190145161576584)) (node (lf 1126004372998078618) (lf 8855301930079440338968) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761939) (lf 8855446061760190873654) (lf 761939) (lf 761939)) (node (lf 8121131065) (lf 950357389318963242) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1613957) (lf 3375385) (lf 639585917903945736) (lf 1613957)) (node (lf 57727112241189) (lf 1008918479804039244) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165191) (lf 8265042151815214858270) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 918844283200045128) (lf 7852630117) (lf 7852630117))) (node (node (lf 1679493) (lf 3375437) (lf 9003056017858387312648) (lf 1679493)) (node (lf 1071961176328683662) (lf 900814493138354192) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114912858300559) (lf 105561169854504) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943819) (lf 1135030259856408672) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268876947) (lf 3187075) (lf 96767761154096) (lf 10268876947)) (node (lf 135802102669479) (lf 8264852997332330070040) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 109962706534472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161841) (lf 116009886548010) (lf 7584161841) (lf 7584161841))) (node (node (lf 1269909) (lf 113260637044776) (lf 1062940778772791334) (lf 1269909)) (node (lf 34638576148511) (lf 9298086838244058185752) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 9298023806540972556346) (lf 1728667) (lf 1728667)) (node (lf 8389566573) (lf 1071979318270083114) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 1062937482117349384) (lf 13355835527)) (node (lf 57728185999369) (lf 116561319755860) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455598217) (lf 954849990474891294) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 109959619477576) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113810124955783) (lf 3359063) (lf 801718803024461838) (lf 113810124955783)) (node (lf 16174686353) (lf 7527136352371890192400) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192783) (lf 112158642372648) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091621) (lf 1004400582565707784) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3691241495) (lf 918841536031588368) (lf 855785095008075832) (lf 3691241495)) (node (lf 66524816023607) (lf 1134990677302902808) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777875) (lf 1135023665873649748) (lf 1777875) (lf 1777875)) (node (lf 1085498367919390896) (lf 134155385176180) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8191210140077751713934) (lf 11544060024) (lf 936845484885508144) (lf 8191210140077751713934)) (node (lf 35738356260921) (lf 1134990677437808664) (lf 35738356260921) (lf 35738356260921)) (node (lf 16980353237) (lf 1008908579166224442) (lf 16980353237) (lf 16980353237)) (node (lf 115457101795695841518534718) (lf 1004403883919212594) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 155659) (lf 7584096321) (lf 122608700391484) (lf 155659)) (node (lf 352291) (lf 1135014320964337722) (lf 1044939574134423612) (lf 352291)) (node (lf 565315) (lf 94568604172318) (lf 565315) (lf 565315)) (node (lf 1013431976714698912) (lf 8855355995265201438784) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7379382255801213173892) (lf 3227955) (lf 8560081958509419560968) (lf 7379382255801213173892)) (node (lf 15906250925) (lf 8264825971336519286800) (lf 15906250925) (lf 15906250925)) (node (lf 59928820162629) (lf 123156845821992) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642313) (lf 1135019264740130892) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114908697059465) (lf 3211625) (lf 1062930883168141332) (lf 114908697059465)) (node (lf 12416606357) (lf 9298077826646756917264) (lf 12416606357) (lf 12416606357)) (node (lf 132505178595529) (lf 138546921832488) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503521126143666995278) (lf 950352989393338382) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 101715094462601) (lf 1080971123154092056) (lf 1071986464424575084) (lf 101715094462601)) (node (lf 33539064422427) (lf 7527109335172172431384) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120967257) (lf 864791192469504054) (lf 8120967257) (lf 8120967257)) (node (lf 16443662549) (lf 1004403883113906214) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1409359877) (lf 3162383) (lf 1062972120760156228) (lf 1409359877)) (node (lf 10846928731713944436742) (lf 105564056043584) (lf 1099008059235991612) (lf 10846928731713944436742)) (node (lf 7822338331541218279556) (lf 837756400163045406) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 9298167925027583557696) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3350935) (lf 1062924286098374664) (lf 13624500363)) (node (lf 12819193999) (lf 837748699420753936) (lf 12819193999) (lf 12819193999)) (node (lf 15906611405) (lf 927843783054671912) (lf 15906611405) (lf 15906611405)) (node (lf 131957033582792) (lf 1008922873220038740) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 12013707411) (lf 3178869) (lf 1044926383753330726) (lf 12013707411)) (node (lf 31339772796967) (lf 1008885489824694288) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906966672) (lf 918839888643194944) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856913489) (lf 1004396185324437524) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3959644179) (lf 1008913529518686238) (lf 1098968476816998436) (lf 3959644179)) (node (lf 173727132655674) (lf 7822320290746845429784) (lf 173727132655674) (lf 173727132655674)) (node (lf 614427) (lf 1080963974181027894) (lf 614427) (lf 614427)) (node (lf 2056315) (lf 122606955495466) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1105927) (lf 3490073) (lf 7674512142180183867400) (lf 1105927)) (node (lf 31338833174537) (lf 112161125810252) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120437257) (lf 900806795349000222) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 927851482454802504) (lf 7852564517) (lf 7852564517))) (node (node (lf 17043571204107) (lf 3359055) (lf 792721504877281294) (lf 17043571204107)) (node (lf 62125695639569) (lf 94567664648208) (lf 62125695639569) (lf 62125695639569)) (node (lf 8191291231262545068174) (lf 927851479636181032) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224444023324234301610) (lf 138546921832568) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268876933) (lf 3473791) (lf 1044931881311469616) (lf 10268876933)) (node (lf 100617327796375) (lf 711652312464211992) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406084) (lf 112161729740876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107217) (lf 116010423418930) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302559) (lf 123156241842216) (lf 8707664936990316838954) (lf 1302559)) (node (lf 11732696719620923932726) (lf 954846691940007960) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 9224371956932425629850) (lf 9298059835337991585850) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 68727329366077) (lf 950360688256548912) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1122313) (lf 3227943) (lf 6493992579054663139336) (lf 1122313)) (node (lf 1342130965958639626) (lf 123158389522528) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 119311039013001) (lf 1008893186003435550) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274567) (lf 8855365009061525962828) (lf 7047274567) (lf 7047274567))) (node (node (lf 1187857) (lf 3359067) (lf 936826793187835918) (lf 1187857)) (node (lf 1080969475564863632) (lf 8855301925681393827856) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62127843418185) (lf 1135020364117164072) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091565) (lf 1004403881100640264) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671546515) (lf 89619862323216) (lf 104464342564924) (lf 10671546515)) (node (lf 35737953443865) (lf 900814493675225112) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777815) (lf 1135030262943416416) (lf 1777815) (lf 1777815)) (node (lf 7986913395) (lf 1004399484933111844) (lf 7986913395) (lf 7986913395))) (node (node (lf 106113677910169) (lf 11544060030) (lf 1098975073886765104) (lf 106113677910169)) (node (lf 4362592313) (lf 864777994169024542) (lf 4362592313) (lf 4362592313)) (node (lf 2072797) (lf 9298239979323086733370) (lf 2072797) (lf 2072797)) (node (lf 8523849793) (lf 1044957721042681906) (lf 8523849793) (lf 8523849793))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 129756532932668) (lf 1204357)) (node (lf 1400995) (lf 900825483422752832) (lf 936856480001851452) (lf 1400995)) (node (lf 1613893) (lf 7600878300367170224158) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 7822347334334842257472) (lf 942181) (lf 942181))) (node (node (lf 900803498022609028) (lf 3424567) (lf 828737102253850632) (lf 900803498022609028)) (node (lf 12819243179) (lf 684626316653428752) (lf 12819243179) (lf 12819243179)) (node (lf 12249124497688531386436) (lf 11543756840) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 108807751488355205487820872) (lf 8855446074954330406990) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 14026940553) (lf 3195245) (lf 801730904363253796) (lf 14026940553)) (node (lf 16443138197) (lf 8855364976076177129488) (lf 16443138197) (lf 16443138197)) (node (lf 123709085556937) (lf 918834391085056054) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194347) (lf 116008006680590) (lf 16175194347) (lf 16175194347))) (node (node (lf 101715631349897) (lf 1135014318682636312) (lf 8560036937906308562980) (lf 101715631349897)) (node (lf 105015911276715) (lf 8855274908481676066840) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901657) (lf 900819989488533558) (lf 8120901657) (lf 8120901657)) (node (lf 1135041812513980628) (lf 1004410480183771174) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4630683653) (lf 3457297) (lf 1071979320820219984) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 954873085252239432) (lf 8781713142954398154832) (lf 10847144912192639614982)) (node (lf 1630279) (lf 7527136360068471586846) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 1080969472141819968) (lf 1990819) (lf 1990819))) (node (node (lf 1679499) (lf 3260741) (lf 8560145008904202862600) (lf 1679499)) (node (lf 16040583335) (lf 927820693310341136) (lf 16040583335) (lf 16040583335)) (node (lf 44535523139599) (lf 1135009369000722472) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315742763) (lf 1135023662652391508) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220629) (lf 3309941) (lf 801734202898137130) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 1134986279257047056) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 696403) (lf 1080969475228827712) (lf 696403) (lf 696403)) (node (lf 62129856716849) (lf 1004407180440879124) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269899) (lf 107212987940894) (lf 801731997163995174) (lf 1269899)) (node (lf 173731159212093) (lf 9298059816646293913624) (lf 173731159212093) (lf 173731159212093)) (node (lf 1810635) (lf 100064014827574) (lf 1810635) (lf 1810635)) (node (lf 16980599027) (lf 1004410480452206634) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2617434119) (lf 3440927) (lf 792721504474628104) (lf 2617434119)) (node (lf 26940786647049) (lf 1080977173353726030) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135164195684672269221896) (lf 918821193455861790) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 954873080621727816) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365067) (lf 3539279) (lf 855771899660582926) (lf 87420906365067)) (node (lf 1369155862660448272) (lf 8855256889685120040976) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1712209) (lf 109959216431144) (lf 1712209) (lf 1712209)) (node (lf 13429734148749317144652) (lf 1004384089891045384) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1220741) (lf 878285499884830736) (lf 828760198708920370) (lf 1220741)) (node (lf 9076653869361651925158) (lf 864774695634141208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729171) (lf 1008919577772163150) (lf 729171) (lf 729171)) (node (lf 132507191877809) (lf 14161281084) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10551960982613777367054) (lf 13087211560) (lf 8707718980185845383210) (lf 10551960982613777367054)) (node (lf 12953575607) (lf 1008889887468552216) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 918836587021303866) (lf 6241820749) (lf 6241820749)) (node (lf 139105000128748) (lf 1004407182319927344) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 40133852274697) (lf 3195179) (lf 8560027915313891016712) (lf 40133852274697)) (node (lf 11611234443) (lf 1135039060579942512) (lf 11611234443) (lf 11611234443)) (node (lf 7969930299079227113608) (lf 9298239963929923944478) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6912794663) (lf 8855392030659290234956) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509398537) (lf 3539291) (lf 1098956382189092878) (lf 44533509398537)) (node (lf 11289920813158002606098) (lf 7527172381168909221904) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62127843418129) (lf 116556286296104) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127393965) (lf 882780299325898760) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282159239) (lf 89619862372368) (lf 129753110380604) (lf 12282159239)) (node (lf 11511056563710617518104) (lf 1080958478770372632) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2023647) (lf 131952939090032) (lf 2023647) (lf 2023647)) (node (lf 16443662515) (lf 122606552842276) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805780625) (lf 1080971125167358006) (lf 8707908134668730171440) (lf 10805780625)) (node (lf 4362575921) (lf 1008893184392364062) (lf 4362575921) (lf 4362575921)) (node (lf 1040479) (lf 1135009369135480890) (lf 1040479) (lf 1040479)) (node (lf 8523751521) (lf 116010825252920) (lf 8523751521) (lf 8523751521))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 134155384815676) (lf 1204359)) (node (lf 1315106069458231330) (lf 927848738507571264) (lf 1044949469739221052) (lf 1315106069458231330)) (node (lf 97926681079912863791333380) (lf 9297978755151535980574) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 9298086860234290741312) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033517067) (lf 3277113) (lf 8560117987306438590472) (lf 5033517067)) (node (lf 11879637135) (lf 7822131135164449013776) (lf 11879637135) (lf 11879637135)) (node (lf 14027432139) (lf 927841584031383592) (lf 14027432139) (lf 14027432139)) (node (lf 108807751488355205487591464) (lf 9298239990318203011150) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 97317584773257) (lf 3342701) (lf 1044925284241702948) (lf 97317584773257)) (node (lf 16443023509) (lf 8265096187314162008080) (lf 16443023509) (lf 16443023509)) (node (lf 132505178579089) (lf 100067101835318) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911055) (lf 1004417075643023374) (lf 16040911055) (lf 16040911055))) (node (node (lf 6789122479188201341064) (lf 878304192522305566) (lf 828752495416639524) (lf 6789122479188201341064)) (node (lf 138001528610987) (lf 7379562404179991855128) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272265) (lf 8855364996966898057270) (lf 15101272265) (lf 15101272265)) (node (lf 16577880247) (lf 1071979318001647654) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11074084997) (lf 3227925) (lf 1071986468652433516) (lf 11074084997)) (node (lf 1035927981061849222) (lf 109964249989192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302181895) (lf 8855301933377975222302) (lf 5302181895) (lf 5302181895)) (node (lf 7315726437) (lf 7600977402648716738632) (lf 7315726437) (lf 7315726437))) (node (node (lf 1417361) (lf 3408201) (lf 8560226073697495678984) (lf 1417361)) (node (lf 1071961176731369638) (lf 79172890591248) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644900102929465358) (lf 927847081589604392) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 9298240000213807661152) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182981044251920580612) (lf 3449251) (lf 1044928582776586282) (lf 10182981044251920580612)) (node (lf 105015777091751) (lf 774706007527112728) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 1008916279237279816) (lf 1728659) (lf 1728659)) (node (lf 7584194641) (lf 1062972117538930708) (lf 7584194641) (lf 7584194641))) (node (node (lf 12550660251) (lf 109962102112296) (lf 855775192826740774) (lf 12550660251)) (node (lf 69823350956091) (lf 918817894920978456) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056415) (lf 7600923351756606799930) (lf 2056415) (lf 2056415)) (node (lf 16846250171) (lf 1044957720505810986) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 855771899257929736) (lf 11208302727)) (node (lf 57727112224777) (lf 113262784921678) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035271) (lf 927828392710619166) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 1008916276150272072) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892722831) (lf 3391829) (lf 738668408241160206) (lf 13892722831)) (node (lf 11879686289) (lf 8264979093723850162192) (lf 11879686289) (lf 11879686289)) (node (lf 44535523155985) (lf 1008918473160097832) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091627) (lf 1004393985495842824) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1237015) (lf 864780748316999696) (lf 1044932980823097394) (lf 1237015)) (node (lf 9076653868811560468630) (lf 954846689523728408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679959) (lf 113261241417806) (lf 679959) (lf 679959)) (node (lf 132506789224625) (lf 127557510103144) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8191075032088930599054) (lf 123156846370912) (lf 8707691961886615994416) (lf 8191075032088930599054)) (node (lf 12819325087) (lf 9298239960631389061144) (lf 12819325087) (lf 12819325087)) (node (lf 15101305037) (lf 927843786276061242) (lf 15101305037) (lf 15101305037)) (node (lf 139104597410012) (lf 1044957720908464176) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 79791760605864921497911300) (lf 3326251) (lf 7674593206973476683784) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 138551552344184) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443753096) (lf 1134993975972691998) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257831) (lf 8855446073854818779212) (lf 15638257831) (lf 15638257831))) (node (node (lf 1225023082331250702) (lf 3440993) (lf 1044923084413141012) (lf 1225023082331250702)) (node (lf 16308953267) (lf 8855337954478412857360) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192721) (lf 123153356161064) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368015970476) (lf 1004417075240370184) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 31337759285257) (lf 107212584583192) (lf 1044942876427747396) (lf 31337759285257)) (node (lf 12416639129) (lf 6863008534118911098904) (lf 12416639129) (lf 12416639129)) (node (lf 2023575) (lf 7084387493895012302902) (lf 2023575) (lf 2023575)) (node (lf 9224480056519836713138) (lf 1044957720103157796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15100813457) (lf 900827140340645946) (lf 8707718984583891894322) (lf 15100813457)) (node (lf 106115691323553) (lf 86869874638878) (lf 106115691323553) (lf 106115691323553)) (node (lf 1826975) (lf 8265042170506912530496) (lf 1826975) (lf 1826975)) (node (lf 8389599329) (lf 950373882933149752) (lf 8389599329) (lf 8389599329)))))) (node (node (node (node (node (lf 548869) (lf 8121098337) (lf 1099000916973879352) (lf 548869)) (node (lf 8265006124671624741008) (lf 1080971125435793466) (lf 1062950674377441336) (lf 8265006124671624741008)) (node (lf 106115624206496) (lf 954857689606422558) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976714764496) (lf 7600977398250670227520) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110511187370119) (lf 3326257) (lf 6789194527430081380360) (lf 110511187370119)) (node (lf 15906218155) (lf 774702708455309328) (lf 15906218155) (lf 15906218155)) (node (lf 8634004080183119200394) (lf 112161729380392) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 1080976069211586636) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026940559) (lf 3228003) (lf 882786895388966932) (lf 14026940559)) (node (lf 133602945163411) (lf 8265060158517142978576) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573325) (lf 131949851967528) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438324303) (lf 122606285078542) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10330573028832560971784) (lf 927848735823216664) (lf 1062977066146562152) (lf 10330573028832560971784)) (node (lf 34638710399027) (lf 819738703521300504) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901717) (lf 837769594705231926) (lf 8120901717) (lf 8120901717)) (node (lf 13724936103172250566740) (lf 1004396186532397094) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 1597587) (lf 3178761) (lf 1071979319612260414) (lf 1597587)) (node (lf 15369347237) (lf 105564055994432) (lf 1071984262045827132) (lf 15369347237)) (node (lf 117111478853765) (lf 7822257243650597011486) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 954868682575216704) (lf 1876131) (lf 1876131))) (node (node (lf 10403045515) (lf 3326269) (lf 882780298319200264) (lf 10403045515)) (node (lf 12819194023) (lf 711647914417700880) (lf 12819194023) (lf 12819194023)) (node (lf 15906513101) (lf 864793387331960872) (lf 15906513101) (lf 15906513101)) (node (lf 131957033582820) (lf 8855446078252865290324) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3422724115) (lf 3285391) (lf 91270203015206) (lf 3422724115)) (node (lf 134152767963284) (lf 8855446040869469945872) (lf 134152767963284) (lf 134152767963284)) (node (lf 8855446076609906966728) (lf 102266125090874) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946257) (lf 1004392886789505044) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7969822190145161560200) (lf 927848736225869854) (lf 1044925280483246116) (lf 7969822190145161560200)) (node (lf 1126004372998013082) (lf 864774699392434200) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761931) (lf 1008906380142968886) (lf 761931) (lf 761931)) (node (lf 66528306077753) (lf 950360687853895722) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11074183301) (lf 3408153) (lf 7674485120582419595272) (lf 11074183301)) (node (lf 31339370061863) (lf 1080976073842098252) (lf 31339370061863) (lf 31339370061863)) (node (lf 8486430125394151096454) (lf 8855337962174994251806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 918844283602698312) (lf 7315693637) (lf 7315693637))) (node (node (lf 1679533) (lf 3391821) (lf 666610814203101198) (lf 1679533)) (node (lf 1450033) (lf 954857688666898448) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 1135012667535654952) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943787) (lf 1135039055815180400) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220755) (lf 3219847) (lf 855780696961564720) (lf 1220755)) (node (lf 105015642841255) (lf 8855148807692109463576) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762089264516544363790356) (lf 927853684967718988) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129454063665) (lf 122606956314666) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1319061) (lf 113262784528424) (lf 1071947978161750054) (lf 1319061)) (node (lf 69823216705591) (lf 927825094578389016) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056395) (lf 864793391492759610) (lf 2056395) (lf 2056395)) (node (lf 8389566525) (lf 1098994318964588586) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 11208417415) (lf 3326245) (lf 1071944681372106760) (lf 11208417415)) (node (lf 1400875) (lf 116559172321364) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 9298113863140357341214) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 1135017065716875336) (lf 1892455) (lf 1892455))) (node (node (lf 13892706439) (lf 3424599) (lf 828740400788733966) (lf 13892706439)) (node (lf 106114751766673) (lf 7600923328666862616592) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412305) (lf 1008919572671741992) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057823949) (lf 828737103797354504) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268893331) (lf 1008913528579162128) (lf 1044936279357980728) (lf 10268893331)) (node (lf 31339772715033) (lf 83571339755544) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827033) (lf 116559776301140) (lf 1827033) (lf 1827033)) (node (lf 1085498367650955440) (lf 1004393987374891044) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805829785) (lf 11543707715) (lf 1044931877553012784) (lf 10805829785)) (node (lf 35738356260913) (lf 94568603516958) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810645) (lf 9298167921729048674362) (lf 1810645) (lf 1810645)) (node (lf 8523849849) (lf 122607492366386) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14167657960940944228416) (lf 122609505796156) (lf 77978150488493595035746308)) (node (lf 417827) (lf 102265521160250) (lf 1062953972912341052) (lf 417827)) (node (lf 1614019) (lf 94568604221470) (lf 1614019) (lf 1614019)) (node (lf 1013431976446263456) (lf 918839885153534016) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 900799099506311300) (lf 3277107) (lf 6789203534629336137736) (lf 900799099506311300)) (node (lf 15906218149) (lf 8855121781696298680336) (lf 15906218149) (lf 15906218149)) (node (lf 59929625468997) (lf 131952938975272) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528037642281) (lf 954876378753957966) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 114909770817679) (lf 3228009) (lf 747687708834709540) (lf 114909770817679)) (node (lf 16443187379) (lf 918813497277120528) (lf 16443187379) (lf 16443187379)) (node (lf 132506252353743) (lf 837769597792239670) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503584177088541573198) (lf 1004396184921784334) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 88520954912905) (lf 89620399194136) (lf 6494001601647080685604) (lf 88520954912905)) (node (lf 67624059232299) (lf 7600896311467144855576) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510288921) (lf 8855337975369133785142) (lf 6510288921) (lf 6510288921)) (node (lf 139104664461525) (lf 116009617293350) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2483101701) (lf 3293455) (lf 1099000917779185732) (lf 2483101701)) (node (lf 10847144912192706764834) (lf 107215269642304) (lf 8707908145663846449220) (lf 10847144912192706764834)) (node (lf 8412634141899923931268) (lf 9297996769550045495326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 1008911878103760960) (lf 1990891) (lf 1990891))) (node (node (lf 1187979) (lf 3547567) (lf 1071931485487333384) (lf 1187979)) (node (lf 16040583339) (lf 864770297587630096) (lf 16040583339) (lf 16040583339)) (node (lf 8707854109071898132676) (lf 1008908577555300392) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957033566408) (lf 1080980466855444564) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 12013723795) (lf 3195253) (lf 1062940782262845478) (lf 12013723795)) (node (lf 34638441930791) (lf 1080943083460100112) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855446076609906933904) (lf 927847087897952320) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856913457) (lf 1004399483859370004) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3959644171) (lf 1080971123556745246) (lf 6789194543922755797030) (lf 3959644171)) (node (lf 1423205656265465914) (lf 8265042148516679974936) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 104576584825608356753915930) (lf 9298239977124063477814) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523849851) (lf 950363986388828202) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1006706695) (lf 3522841) (lf 738678308946083848) (lf 1006706695)) (node (lf 57728185999399) (lf 112163273293900) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 7822338308443889827870) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 927851482857455688) (lf 6778560549) (lf 6778560549))) (node (node (lf 43431850270727) (lf 3408207) (lf 801728704132038670) (lf 43431850270727)) (node (lf 62126769446929) (lf 94567664697360) (lf 62126769446929) (lf 62126769446929)) (node (lf 8781650092566125297806) (lf 954873077803057192) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941613) (lf 116009886015530) (lf 1941613) (lf 1941613))) (node (node (lf 1253525) (lf 3506559) (lf 1062946279820984368) (lf 1253525)) (node (lf 135801968418983) (lf 94568200863768) (lf 135801968418983) (lf 135801968418983)) (node (lf 8117540287063797563540) (lf 1135019267827138636) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107185) (lf 122607493185586) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551960965571011592206) (lf 123158389325864) (lf 828755793951522858) (lf 10551960965571011592206)) (node (lf 106115691405495) (lf 9298113859841822457880) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321749) (lf 900822188511789114) (lf 6510321749) (lf 6510321749)) (node (lf 68726792364093) (lf 1004403883784994864) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 40133315338247) (lf 3260711) (lf 6789140484234552836104) (lf 40133315338247)) (node (lf 10994736881380117200906) (lf 1135030264486920288) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107132035209) (lf 9298167906335885885470) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 927853681478058060) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854089) (lf 3391835) (lf 1044913185855340558) (lf 26939175854089)) (node (lf 1466419) (lf 864770301345923088) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 113258154016808) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057627309) (lf 116007604027400) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12282159251) (lf 79172890812432) (lf 107762877497404) (lf 12282159251)) (node (lf 66524816023593) (lf 927836091439497240) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728711) (lf 123156846067808) (lf 1728711) (lf 1728711)) (node (lf 7852679219) (lf 1004400584444756004) (lf 7852679219) (lf 7852679219))) (node (node (lf 123705863954585) (lf 13087637630) (lf 8560226095687728234544) (lf 123705863954585)) (node (lf 4362592305) (lf 900806791724859422) (lf 4362592305) (lf 4362592305)) (node (lf 1826911) (lf 1080966173606936634) (lf 1826911) (lf 1826911)) (node (lf 8523817073) (lf 1062972119552196658) (lf 8523817073) (lf 8523817073))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 129757338239036) (lf 1335429)) (node (lf 1466531) (lf 900827140743299136) (lf 1044942872669356092) (lf 1466531)) (node (lf 46734412161093) (lf 8264961087021922041886) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 8265069192104676802624) (lf 876647) (lf 876647))) (node (node (lf 1138699) (lf 3506487) (lf 7010591485112017682440) (lf 1138699)) (node (lf 11879669903) (lf 711647908646338576) (lf 11879669903) (lf 11879669903)) (node (lf 12249124504285802504266) (lf 837769590141796392) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 108807751488355205487820840) (lf 1008919574282502222) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11879587985) (lf 3244397) (lf 828752502127525924) (lf 11879587985)) (node (lf 12416491669) (lf 927820696129224720) (lf 12416491669) (lf 12416491669)) (node (lf 132505178579145) (lf 954863188104085558) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058063) (lf 122605076447246) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 119307817394313) (lf 89620399243288) (lf 6789194542823244169252) (lf 119307817394313)) (node (lf 105015911276699) (lf 837753101628162072) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272277) (lf 8855355989767643299894) (lf 15101272277) (lf 15101272277)) (node (lf 8523817079) (lf 1004417077253636134) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 4630814725) (lf 3522833) (lf 1062977070374420584) (lf 4630814725)) (node (lf 12282290311) (lf 1080973874818842696) (lf 8781713156148537688168) (lf 12282290311)) (node (lf 5302198343) (lf 7600923336363444011038) (lf 5302198343) (lf 5302198343)) (node (lf 1597603) (lf 1135012667536113728) (lf 1597603) (lf 1597603))) (node (node (lf 13758734475) (lf 3293509) (lf 7674728314962298044424) (lf 13758734475)) (node (lf 16040386703) (lf 954842291477217296) (lf 16040386703) (lf 16040386703)) (node (lf 61028331806735) (lf 102263037575208) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960491) (lf 116556689244244) (lf 7449960491) (lf 7449960491))) (node (node (lf 46730922074131) (lf 3342709) (lf 828755800662409258) (lf 46730922074131)) (node (lf 93696104730989123407757334) (lf 79173293899792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1745107) (lf 105564659974208) (lf 1745107) (lf 1745107)) (node (lf 7584194665) (lf 1004410478975811604) (lf 7584194665) (lf 7584194665))) (node (node (lf 1532059) (lf 13087637544) (lf 828753594928267302) (lf 1532059)) (node (lf 1564735) (lf 900803496814116888) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 1135007170112225334) (lf 2056413) (lf 2056413)) (node (lf 16980599019) (lf 950373881993625642) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4765048839) (lf 3473695) (lf 801728703729385480) (lf 4765048839)) (node (lf 57727649128485) (lf 113262784872526) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877768) (lf 9298077834343338311710) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 8855446071655795523656) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956875) (lf 3244369) (lf 936836692953399310) (lf 9731956875)) (node (lf 1369155863667154960) (lf 819734305072136208) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 44535523156041) (lf 1135017065582231592) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429788193594314408012) (lf 87970057707528) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 14295408773) (lf 878288798419763216) (lf 97867272781874) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 900803493189976088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729159) (lf 1080977171810222158) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 14966587452) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 86441664369572064459407374) (lf 138551552344104) (lf 801737494722134064) (lf 86441664369572064459407374)) (node (lf 106115691372703) (lf 9298167903037351002136) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389369941) (lf 8265069188806141919290) (lf 8389369941) (lf 8389369941)) (node (lf 139105000128732) (lf 950367285326413872) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 40134926016521) (lf 3244331) (lf 6494001586253917896712) (lf 40134926016521)) (node (lf 15772000427) (lf 131952335110256) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 1080950780444147742) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040927463) (lf 954875279242330188) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225005488064806920) (lf 3318163) (lf 747685509006147604) (lf 1225005488064806920)) (node (lf 11289920815357025861650) (lf 7600959357463881646096) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62128917192777) (lf 1135023662652096552) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167116) (lf 936823494854443016) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 6715326495144419672198) (lf 79173293465616) (lf 130852622024764) (lf 6715326495144419672198)) (node (lf 11511308769138242404392) (lf 94568201519128) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1826967) (lf 138550008840312) (lf 1826967) (lf 1826967)) (node (lf 16846348531) (lf 1004407181514620964) (lf 16846348531) (lf 16846348531))) (node (node (lf 12953329817) (lf 107214598504502) (lf 8781695110963702595632) (lf 12953329817)) (node (lf 4362543153) (lf 1080950779504033822) (lf 4362543153) (lf 4362543153)) (node (lf 778271) (lf 7527172407557188288576) (lf 778271) (lf 778271)) (node (lf 8523751489) (lf 122607895019576) (lf 8523751489) (lf 8523751489))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1004410481794383934) (lf 1335431)) (node (lf 10773348921001831055364) (lf 954870336271843392) (lf 1062963868517138492) (lf 10773348921001831055364)) (node (lf 97926681115941660810297348) (lf 819742002056183838) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 927847084810944576) (lf 1892581) (lf 1892581))) (node (node (lf 1171595) (lf 3178813) (lf 8707691939896383438856) (lf 1171595)) (node (lf 16040468647) (lf 8264852992934283558928) (lf 16040468647) (lf 16040468647)) (node (lf 13758980293) (lf 1080963973643681832) (lf 13758980293) (lf 13758980293)) (node (lf 108807751488355205353373736) (lf 1080977168723214414) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 114909770817673) (lf 3162479) (lf 765703206855852070) (lf 114909770817673)) (node (lf 101167016476820) (lf 8855391997673941401616) (lf 101167016476820) (lf 101167016476820)) (node (lf 132506252353737) (lf 100067101884470) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796814) (lf 1044957718626762766) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7969714099905612644488) (lf 864780749256523806) (lf 8560118002699601379364) (lf 7969714099905612644488)) (node (lf 138001260109995) (lf 7527136356769936703512) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272217) (lf 927841587252805686) (lf 15101272217) (lf 15101272217)) (node (lf 135805928259766) (lf 1099000915765919782) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 1099008066416705644) (lf 13221568645)) (node (lf 26940786663461) (lf 1135017070347386952) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 864777997927317534) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 7822338331533634011208) (lf 7852597349) (lf 7852597349))) (node (node (lf 1679505) (lf 3424585) (lf 8707800026287440527368) (lf 1679505)) (node (lf 1071953479747289230) (lf 1134986279256391696) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100949364644900102929432590) (lf 954868679756480552) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 1080987064327864416) (lf 15906726091) (lf 15906726091))) (node (node (lf 1243039678052057092) (lf 3473785) (lf 1071950180540858410) (lf 1243039678052057092)) (node (lf 105015777091735) (lf 6862900447727854010392) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 1080973873275338824) (lf 1744981) (lf 1744981)) (node (lf 7584194609) (lf 116009483894820) (lf 7584194609) (lf 7584194609))) (node (node (lf 12550627475) (lf 109964249595944) (lf 882796790993616934) (lf 12550627475)) (node (lf 35738356211743) (lf 9298077831044803428376) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826971) (lf 8265006138411358617658) (lf 1826971) (lf 1826971)) (node (lf 1135045111048913082) (lf 1062965521945559082) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 882793497022201864) (lf 13355786375)) (node (lf 31339370061833) (lf 1008922877850550356) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912455614601) (lf 927828393113272350) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 1080973869785677896) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480971) (lf 3424597) (lf 747675607495917582) (lf 10671480971)) (node (lf 16174686381) (lf 837748703581650960) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412361) (lf 1080976068271767592) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873069) (lf 950352988990685192) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080579607) (lf 864770297789153296) (lf 1062947379332612146) (lf 2080579607)) (node (lf 1515577) (lf 1008889885857480728) (lf 1515577) (lf 1515577)) (node (lf 974919) (lf 1008922876307046484) (lf 974919) (lf 974919)) (node (lf 1085498367919587536) (lf 127558315409512) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8191210140627843104918) (lf 123158389948512) (lf 8781478938181588418608) (lf 8191210140627843104918)) (node (lf 12819292319) (lf 1080947481909264408) (lf 12819292319) (lf 12819292319)) (node (lf 16980386013) (lf 8855392020763685584954) (lf 16980386013) (lf 16980386013)) (node (lf 8523833455) (lf 1062972119417978928) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 79791760605869319544422404) (lf 3178801) (lf 8560036922513145774088) (lf 79791760605869319544422404)) (node (lf 11879686315) (lf 10939777144) (lf 11879686315) (lf 11879686315)) (node (lf 1663051) (lf 100067101294632) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 1008918474770874444) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090457605750792) (lf 3473761) (lf 738671706776043540) (lf 10035389090457605750792)) (node (lf 12550824083) (lf 900799098364952592) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 1135030259721961512) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9298226494919463764140) (lf 1044957718224109576) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330428896601853558792) (lf 878304192119652376) (lf 1071964474192019524) (lf 10330428896601853558792)) (node (lf 106115288719513) (lf 7084369463003828371480) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002143725928598) (lf 8264979114614571089974) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 1062972118612672548) (lf 2007157) (lf 2007157))) (node (node (lf 15101075617) (lf 918841538850160698) (lf 855785088431390776) (lf 15101075617)) (node (lf 106115288670369) (lf 837764099294576670) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 8855337980866691924032) (lf 1843297) (lf 1843297)) (node (lf 8389599297) (lf 1004417078461595704) (lf 8389599297) (lf 8389599297)))))))
set_option maxRecDepth 524288 in
private def p36603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42a296cd2d100a642cc96c8230a5bf1dd486152dd8f9a0eca96dc20b045e08c4198805321660ab482352d98ce60abc86052d184160cbc117822d0ce6014c86082b1208d213e3978696903714fc2a190b7102b103c1d8c4ab0865011e854881b218620541d8802b009642dc023904d0f8e213a95ac945111124c61f383890759213e2a1864b213624c449a8127109d24c63b7884f8616424a411c823109d0ec640a909b2152206c86183b121160844968904d256a42fc3e687d50e7e0c2c849820f0ede049c498881311120bdc1c5908525b20a0c11452d98cae089c3b48d72926b1e1409f881f903e24d2498c81b218642a495a90bf0f9a1914968904d122624b43c2853f0a8642dc20786630866122449852b5a5a2413440a909b2152206c86182110cba08a4142830b210a424c106838b0ede049c17b92b525af223449c8876a5ab1acc33486d30c3a244c4a28904a5a3205418b909a8fab1f542db87dca59f01942bf52a3881e10ca498c81b218642a485f87cd0c8a0ec484592cf0db522d645a8825924e24ca40ac3b1211642a41f8881b2186010c9518283051e421485f820d0f9a2054826831121260e2c95a8819a54a0eba40ac3b1211642a41f8804325460a3c40d90c3217e1f3411386450506421435a820d1df63bdc40c853f0a86150485b840f0866122436c8913122a204c40a887311024ad41368389071a0e3c04e8099216616bc82388ed104a20c407c82d7057248f240cc3b1211642a41f8804325460a3c40d90c3217e1f3411386450506421435a820d25a2098412390bd20fa4b543698913122e204c40c8873107a24c41368787000600341b9813ca5ab19f439086a6a5a70ad485952d19036430c85490bf0f9a191435a83b121164b24967c7210e7648f485e92cd8cee1a9a965c81911460ed2964c6d305a64ab448a52a38762422c10882290cae197485e90bf0e7609843b48c8e90374a8c141881aa55b251c44052a38cc208449519085041a0ec484590a9255a4ad443983191026426c44f92c787e20eb2956d08507164ab2962c82112394b0e4a28868a583206443649098c3a208448452bf8d6a09aa35fc6bf0b994af639f82d2a5770b4c95cc869128a21fa95bc3f505a54ad613586b5051e42fa958c4490d3920e64358421928e21d21d8c42107620a6c85943b188420ec4958838921510ec694c8289252242dc49790c31072426c10880430452195c32e90bd217e1e9c1d890a8a56722244a2892c876341342a1864b21360f943e687871262206445183b0a5630a4c84252ad8626424a955c7e30799206e330881aa54b4a8444f44218842430c497c6610512206e10892a2884341f4144821108424a9485e4421a1521f1c144883921361e9c31f9299209a093c337892f0d36112495587871266206c45a869708424ab2957c40f0096198c21752ad85124ab439b90bea55b1c8432e86fb0d761cac8604421a532413424492ad216e103401a8420a55b1cdc25590bea55714fc2a190b72553103c0258663086124be144883921361e9c31f9299209a243440a8915125e1e1c3c1853f0a86186c85b840f0096198c219848909561b6485f4841841608ba40fc81f10814a9e10892a58cae4a8e0218228a5432514439529f90d6251c445529d841e002c02682f5065208f294dc11720c14a660e39060a52f0a4c83e52958b324a4e2f38550916724e44594839a52242dc94a802b008e413418583192126430c854820f024e1dbc2a1813f252620e294ad291216e0844114831706160c6431d865d209a424c86190a9217e049c2a1820f0ede1f343c2892d2527204c44482f707160e1c842829521654a46108804b0cc608a2947c917251b24e4430528b8c9200cc11147018d9602b413e46fd8dfa18843805289841a014c118528790624a0e4a58850a503197c2154e4b8ac6215449e88e696a331cc59780d11d352bde57b9283250213b426b8b1495ef2d449408afd09b62bda5a8cb511c8613747254b5189ea13a471e436586de0d941b88b5096ff0da41b98b7ea50b1fec3f387ff1c694a0e27d84ef09c639b2940cb051612138457a527b8f4649ea93fc0510cde08c285dc40d006e108420e90bb0896150c82650bba186112c85d527d99221a446a0527b8e6e1f1476352798eea194c3ca52778c721c5c37d46af8d5e2fbc624868f188d49d649f927392562302938c5f90b3a148430446af8d5e2fe43468bf68d5f1a443498c728d5b1abc30f86aca4df092c11f9074a4af06c40ee44678bf6495a22dc46708b615fa7ebcfd91fae15fa936d2630e3d49ae2bf85cd0eee1e7a934c3a924cf1ef43dd863888fb06ec014447788fa15a423b5265881e152c32f8432a4c71b1436185cca4c306cc0da8028a4bf23ec34fc94911b91a7634f86110d39124e2408492a4ab16742fc850b24aa16d4303525d8bf610fc24185050999496e3dc925984e60e9a92bc43f09a1495621f85f90a161332929c5f90a2a17743035251890612ba927d077210e093c846524d830a0e8e428894b1089069e42c8901129d06760d3856d03390e861d185cb0741492e35a86d2a49319a435b870ca48f194c3525245817e02f437d46f18dc21bc431c52438dc61bcc31c5241837a077a91fc1b103bd48f686090bf0e52422a050c0a1014a173291dc20d071209aa91cc209043d) (ReplayFast.packedGroup 6 0x4bc2965c20910d221ac4a2894710ba21d410e861325e1127e023907304820824859832f2152127c4a2885d114b08741d6821b0c92430c1d890be90274b2c43046b1924e2292011c27f210a005484d804720e60824358828d217e42a4324881320fa090410e885d128a21a4439802321664b8c15190c0a5e3026413652e38ce64bc2011c32f0045204e00a909b008e41cc854828d217e1924358827f210a0824971822300060a6c85983e50712204c13752e390ba251443992e301320a7482352fb8f920eba971c6b1008e41cc104826ca177005484d804720e60824111821b0c86090485e92fb20f93be62ed8550916f0824120822e8dfb011c8398293052a41f4859824125a11af62f687d6895b17943eb449f90d221cc0114399808e41cc1048ef704d2430404c82a5208d015630b8234802b011c83992e300aa42fc0239073061e430c3268015070a082411188611272228c1cc9085072a42a485987cd07d20eba1ccc85d128a21cc02a90bf008e41cc00a838504124afa110d2a110b9015600a8055036e088202ac01500aa011c83982090d7a0e7c3dc839921524214859830d061e413486180330c9a088c42e8865128a23dc43988b71dee43043a7828d008e41cc861864d0df21bf432d8651091242dc85d90bc84433be477e849f044112a647b88b68443015414684a9002a42a4360839500aa011c839820905260a6414b907d2182411c3398053095a1bec31d865b0ca242dc85e8037048a0884118929ba5862172256d0c12166011c839875905c642f412283e90fc63322254c4a90056421400a838500aa0e9c256929b10ba2514439804720e60824151930ba5ca09aa94dd29b217a194437d86290d4d12b6023907304121d643a790bd21824a6c35b885d128a21cc13544a98952025c8428015070a01540239073041212b437e87590e9e42f486086b704de21dc49c886125364b8e019830d20994a6e02392f720e5206e1048222895b12a477c8efd0bda0282254c0552536032224fc4a1095a173222dd2a104d910ce24f85cc82631f8c3854015808e41cc18790c30c9a0c3482680332152015410b8209044621744a2886910e6116c00a830906520ce419d90b320fa008c84280a325c61b1c14b90c1208e19cc092c0530469008e1c4826b04d2185c0048234802b011c83982090c9a00cc1118863124e20fc10b8125026204fc013801500463be477e853f0a8642dc219881b210910ce13f92e30e02188436484330952173240dc543216e011c83982090c9a00cc11188611272245c40d86550cb642f485f87cd0e6e492a40dc543216e14fc0138015008e41cc32684331036122485f87cd260f1ad436c53038cf218e2971c27f04f91e0e391930688b70154186904d21520c3c8618783008e41cc104864d0066088c4308939122e116c3d190bca5ab1f3436949338e464b52449c44100511e0e3b5804720e6082432680330446218c49389330f05116e315862308b61a9a3c1c7c70f05116e02390730c9a1c843a98759218242fc3e6930680ab085c023907304123be477e908b00aa08fc12b907d217a0cec33e823d003a019c4498309061a0c3c3118779209a430c019864d0446219435588f70892116c45b90b725a710342a1841e9127422c023907300aa08fc83e833b042e095c85e867d047a018c823802104120e14180830d061e413486180330c9a1504842822304f621744308639128a24e4328887311464c0c85f454184120264134887712722184111405580aa1504845805505560a9c86090b321521ccc449523b81324bf277dc01d06111ae604c86b88a834214854854110ba251443986b90132411c15b82b3218242cc77bc6b72475224e2a083e710be4ab416946b9808e41cc104826d25fa1adc1c492d32181015602a894510ba15060239073075a0c3c86143b18cb2011c839802b006e00cc85b904d081e152c1d843ad8412193410e4055a0fa0d7c1778217008e41cc104886910e60c34187904d2152430c019821b10c224e448b83ad25c64214982838f07120e3498587c7008e41cc10480330436218c49389330c9a3bec77b930d04da185c30d86b9045e08c43c1878500aa1e642a083330b5e224c4a488eea61b011c839864d0412002411886190cde1e1485e85430ca242dc022881aa617011c839864d211642fc3e6873f24954b8e0239073041242a4019821b10c224e448b864d26161b1c36092e326114c2e854804720e6082484580330436218449c88a3122e1934051827d050e42fc3e69309055e42cc1f383b4a61342fc860923d260f1acc36943ad808e41cc104908b209a00cc10d88611272228c83e8385260a0eb4842530590e621a413582690c2e002411843ad870a0e5485983e707594c0e1c2804720e6082495f9085072a42cc85483e70f9a0eba980c86125ff24e445183aca5fb082413452fb8cfa084c02390730412088c31d86490c9a193c85f90c3216e1dd420792f98c721b7c35352f78412190c111406980d208f249bc04924c920864108936921f220c0e0c939121d06fe0e081bf00514bd63a282d2a5e721fc97652f1841a21a4439823125df002413652ed8e660b4a1bbc2d30fde0dda975c5e90fad4ba686082b9208d4b9e1c590a8a5cb1adc860481390e6204c44f83aca5c71f3485f48119022003a970c385075a)) (q (ReplayFast.packedGroup 6 0x430c3b7804720e619341048399210a008c83e829d0762411c04c827110ee24e4430888d00ab0bdc002822280470e64842801521260494861876f008e41cc00390b304120cc4179888f124e21bc43c8055208e0a9486086b70ce6008a02ac09900a601541384399802a424c09290c30ede011c83980072166082414b82930532411c83e90c10662014c33982f3253e08d2092c04720e61bf4092863b0c9e192432190b7217e42f43ac839905021b0425586fa87331bf4092800721660054849804720e642141c8888b208e0a7483e8399066221dc49c83948733001c859801521260e441cc43958c2a08241ca488b800e222c02390730dfa049432190bd0c9242fc065930f0589222e37e81250c22001c85980152126011c839820905320a7c152908520fa411c1c8833100a6026411a883904e11bf600390b3002a424c02390730412185c1d8907d06621bf48608299054a4214823839100a608d4435894710ea0e661cc90a88dfb0054849800721661bf4436c38721511bf6023907304120ec483e8617002a424c00390b306621adc8428297208e014c11a886b128e222c30d82f287630a4c14f92e52109049600390b3002a424c0239073041204941d88331065641f484d8293053e0a7484290c1208e0e443348099217a09c443b930f127242fc4308c808763199c1d890c1053e41f433790bd0ca61d4c35343b18c32001c85980152126011c83982090ce641f4149829d210a411c1c8809904e221dc49c8395911a0bca092c125217e0ec41ca90c08763001c85980152126011c839820905320a7c152908520fa411c37e833100a621dc9608234872b049485f800721660054849804720e608241d8894710ea1bf484282970526411c83e8053066208d4436893912460e5237ec20907224afa1d8c125217e001c8598921072b1f8c392870a824b0ec485480152126011c839800721660e1c104822310ba2514434887304d61bf4842907d052e0cc40929046804708d40048270800f008c00390848047008c0239073052a0a9c845823f20f9001e011804720e60824003893910ee343c845823f20fa0ad415990ba800f008c00a9093008e41cc1048861120e0e5448e829b054641f486082410d6e19cc84d80072186320491e90be800f08243b780070445320602390730412499248ec395111a2184011804720e60824845823f04ae41f485e82b5056619f48609047093e21f4456891d190242fc98487c52186194c3b286a6a4cb0c6c945904c99030054849804720e6082493290c30ede088c0028c80a4cb011c8398209247b0ec41114395911a0054849804720e6082430a8395209a049c640d2e705ed0e5602390730c9a430c32490bf0c9e42dc02484ab24c9008e02390730412008c83e82a7056a0acc84290c1208e127c43b893910c22292117c20910c221b410f80010459008e0119085008e41cc45292cb10ba411c4a282b925be4302003c0070c39008e00a9093055e430433992db10d2251442e88a4802b011c8398209002a426c011908b04a6320442e894510d20e5483e822f216648f484282ad25b2411a91ec22f21660e5483e8c8110ba251400a909b008e41cc011908b04a64b7c96592e8845f0e5483e8c8110ba25144398869002a426c02390730046422c1298209065e4b44117822d210a185c97746b9808200a21cac3952166320442e894510e6011c8398209054e0ad415990bb21090e5600a909b0046422c1f58395008e41cc129821704121ae484282ab1df642fc91e864905a6344410e4efb8d82028c143827c8d73005484d802321160fac023907304a6320442e885f128a251c439888105a63bec15b90470d7242a277dd08b0e664302688d2ad10bd0e5600a909b0046422c1c2839521660fac8549301190122de1978673116d320600a909b008e41cc011908b04a622921cac385002a426c02390730046422c1298209072a4214452885d128a21cc98580152136011c83980232116094c84288a510ba251410482b5260a41f2011c023052a421464088a510ba251443980231a1f0a8c972804720e6082415092e29903008c00a909b008e41cc120829b20f91bf614983992109008e01183e30dfa0e1464090a926022292640c385002a426c0239073048241f414990851a2221cc4a2889f07c64b82011c023216632046874d11802a426c02390730412090483e829d208e02641344d0f802a426c85483e51a22320c1b48d3699030be437e48ab842e1de41a78efb04791bf685990a91156421437e80152136011c8398241252d22ae00a909b07ca008c023907304120e24640824120fa0a74823809904d20a7c43a90c1128e22ac68783292555343e6408d0f06d2349a37ec8a510ba251443486fca61f1d64986c6510cfa1a9a971d2f1208d1bf600a86fd21354b7e35b92e2a1774304823849f8d6e4bc2011c49f20fa0a74823827f210a026424f907d2152008c14d90ba914b011c8398209114942ee0239073041242cc1c4826910ee24e4430821d0c920a3485f4023802a426c02390732152127c83e802304fe421410b820904b642f433e829b21660f941c4826910ee21cc49c894510c2227c85d83af006e0a3485b90bf081e19543e692df0c71127e13f9085002a426c02390730482127c15090472597014c10492cb0462184430b821d0442) (q (ReplayFast.packedGroup 6 0x366437845281ab035406c8028a653177428384aea64f17dc0af81d0a64b117c049531190920612985d30b262235e2991c7b70f6a18e2990c5cb0fb522fe49e88bea63f1b9498c531d8bbe07c298dc07915894c6636e8638a177177c9555073a17641cc6b550bb901642ea1cac5f90729223649c888c83e317e40f890bea62f1a4c03b841708b14c5697188baa62703f412f80f88a8f14d42a35311901235d2985c7f326154c3e34786931a7d4c2e3fb8d70a61310dc22b5305a5c620c2972c4d50bee4aac287851925fe34ac6978d2d1176034421b848112964b9297fd2ab0a1e34ac9278d2e903b003c47b881ca5fb08fc8a152f580e60612977c457115f49cc4254837915e20da974c17f25cf212441952e5919a12ea971c94b11994a4e3f98ace830f01cc03b8b6c82ff061c2ac817e990f177c2fc81ef190d153629b854c844714dc111524f8d26164403b843709c6115a85dc7f31add41ce3fc8d78992b1fc469c4c938486421a648c7910fb532363168028991746cc132924e991314342334c858f1a18e21aacc95191a0d540ff90ba9907056c83945798af615e41ab4be785c6100a5a7c4830b9926de193833b06490d561aa8c9319221f9c64a4355990626dc1eb8be7191a17842fc8c91072a16042ce85970b3e18346428c8b169e14d40af8355080a32541af879719110d564db83d519050d4e1a9857d06a932369498c8ca5c316dc2dc83a48aa31e4c2a852df82d60df496dc14f03414b662fc8c86a5a317e485f52958a6e4a52940c535082e1512647c039019122464a58890990f167c305488b8bce222a63fc5ed036e411c554c31b039526de6418c91136e31fc64987fd0ff6323464785f90bc207fc306860b0a4a4aac28c85970b3e2aa40498c85190e322c5a78075082e1e0482f928120d131fe6418c9118fe1e642f69293191a17e40ff860d072a16042ce85970b3e32146458b4f0a6a058c1b58c891929430603a9062991317e464885f521821fbc5548c8f00ea143c0c28c89108a4ab621b88e5929623942b1529399221fc464a50c38a6e4a4a641cc912186320a955c5f90a3e1674303529f829e4a662f681ca91a724ac469529780ea0612256c793095949961c0819ca47b0e0420550c38fe63252860cc910fce1fbc6498c8f0bbe42fe292860ca17732443f98c82829b499c0a650b7879e10021ebc1b107ad0c1629d85cc829b0f6c1d283a7060a0532859c0df0051424e28984d0a10b17f4842508b8b1613e4301508587a6490277cc5371df1216e457885a912b24f444a507d91fa212649e8848a0e70524014504d8bda411e3dc87d69153058c1e2904690a322a442850478b1e17c40d5888903a1343e29b85e30aa1320629b85508a9b108c2a64941a2ca0fc48a349258a6e15323e9c5ed0fa524860fe860a91130e8c0c1444182be222204ac4410afd024e0498011012924762ef87d6920f01d422a490185f20e8246fc5ed0fb1237617c83a49153252c47c43d78bfa0f5c0b981de90c3162429a8860914b1ee444cc5e90dd61f62447c30f0749222e0a881ca829b09ec31c4143829a050c01448758bf221d2444c5f7077606ac0e848758bc2182a439c45910df2374436c949117921a649e88de90c315240c188dd1292211a42cc8dd1292214a413c90110b10e562ef860a86ef163c301421f806e087a195c5990bce153a111c5e30846153a092c3710b2a0612034c07d10d2251441340558d0e1a142bf40238c7e1e8c34b401584261a1c0344007824a008c84580152126011c839820900aa42f412b88a510ba2514444800705ee049c94c904c800f008c845804720e6015485e8257114a217c4a3888110ba2514439839520fa049400390b30412186c13590850556430439782d307ce42a202ac04720e608241bb80550c7619541118037216d01561bb832b2136049402a904d10c20054849804720e6082443782f7000a088c326886c90df0054849876f10db0c6c86148618046422c00390b321520f9c0928131a5fe223202ac023211601541bb88a5059a0e5483e867d024a001c85980152126011c83982090066049c9458223217e1844309861505ee223c49386a7124a1d2c09890c086ef001c8598023211642a41f3812526010cae00390b30046422c85483e7024a0054849804720e60cac1298376909b25041e6c90110990dde452885d10be25144a388a9113222041bb83cc8dfb0fbc97a40558046422c00390b307de01521cac0232116011c839823f002a424c00390b30662049410488a510ba25144348889045a002c178422fa56a217202ac1250046422c00390b3002a424c023907304120154823822f20fa0adc15490c1210a1adc1358875128e220439982d6845f0cc411f82d1110624e41ca822e80ab008c845800721660054849804720e6082402a907d066208fc02982d1257208b21ccc6510d4d015609280232116001c85980152126011c83982090dfa4304155908501324bf443b88751272251c430888d11020e64861864d0ede015237ec2090e661f8c16b888310fe24e44a28861111a247c1d88223000a0bdc30d86190e150ec630886130e150e66011908b008e41cc16882d7047e095c390873320fa42f4860868305e7194c35342718ca21bea092c0072166005443690928047001c8598015212621b400a9093024a) (ReplayFast.packedGroup 6 0x135427387030996355a9ebc4130b994f563308794a7a34f446b693d39ade1f9c6b553d1a79e35ec3f88d76a79f1ff43f58d78a79b0b8c9e5c3d508054f2617183d108054f1e2e78602a777212c0ff93baa78b100c1638100a78708dc01453c18cee194c31c53bf8fde35ba9ded3af1a3a349c0d583c5264d4eee9dd8d6f0fde35aa9ddc8070fea35e29dcc3cf276f06dc3dc88dca76b19649d9c6bb0c714ec6039837306ed4dee068937b09794ebe0f48c0ca75b07a460753ab81a2073a9bac1ab26e94ea60fd8acea74f07ec56653a5a74a2dc42c78d5ea74b16242c18b729a6f07ec5644c9580e634da45cc8b910cd212e64a884b0b3e21d442581f9192949d693a87aa837706ec07081dca74703444a953a18a8a4d0c24d539f8baa124c9a18544a73b1ec44755381a702073a9cdc43f09954e6624088eaa6ef17b49bb5397808a10b29cac65f08614e4e06881d2a72310dc25c40df81be038c014538f8bda4c869909298a71b49840e55363886e4d8a928c50924a12046408890b0d2d4e2e3bf904c8cc7198c951538989e6180a9c3c0d101f14e1638d84caa7070c7c93c83268ebf1c0c3af53818ac212ea9bfc65526fb01149514d2f878a06ac697537b8b5a073a77dc5971df54de63dc87d8a6ef1dfc3eb4873882e17544398546a6eb0f249935373808a10ba9b8c15f01a206049a8c84926a14dbe0728b6aa6db027c064534b8a1a4d2a99fc51f267d4dae21b80d126a222fc22b53698b3a182a9b3c56103094d9602c808ca6c703444a3536191a6215a04ac06101294d7e99185cca6bb1b3c24d535b8bbe42ec9acc6eb11321f742e384af008a10c29abc65f0fa94d5605080c88e27158c9398456890b121438984caa6a71164437c86f0a894cf60b7933ca6a321544688946a69f00e4064801b01194d362cc85508993498c2648486a69710fc2664953886e12ea0bac17512a54d263758768a68f4a0c0e75345882e151c24893439196238206cc5d5082e03642a3486d88a621b424849218bc224829a0c16d00514cfe2ce860ea67b0bec099533b8cbe10ba98bc48309954bfe2ef860ca5e3178430652e5a472344416c52bf890212ea94ec5ad09754a2e0d89298a4ff190c91c5277836e072a937c16d0265495e2ce8606a4a7195421752418bb6165c303523f8d1a116225cc481097142fe17c8352a1271774303508b8e0a12e277dc5db0c1534de1b3933a9a6b00ec01f854e96ff017c2bf495382de00a24a5c4db0da2252624884b925c623124a3c5f32679251635d9276927b084c94e493b8bf6424a49cc5f12115087e327821e924317e449047838c7a1e0a495c20b25e124a61b78b7e924f0924937491f84a249fa48ac20d257d2446104928a83a717dc0e9422d841608b217ac20f05e90bde10782f685e3083c1784231841608c211ac20b046909b6106826c84d30834134426f841a09ba135c20d04d51076206841c883f103420f421d8412087225dc5f30975152629a85488a8b14d42a241d78bee075a0e7c5f7039d07562fb81d48fcb17d43f244c18be6130225fc5f3097d12e62f984b8897b17cc25e421b8412086a007c939001d20f649c883c905324e4414489b9272226a458c947116122864a388a09077251c41d485f928e217a482c9471229232e49588ca906b24ac41a4817927a205a47bc93d127523a64a488e8918f252446348eb929623aa456c8ad12a523d6456892891e722b448848b9915a22e246cc8f711b120be47b882e905723dc415489d924e227241fc927107d18764a2861c9023251440848f1928a247a416c94510591876482861c8b5f23d42d748ef91e616ba476c8f10b5d23ae47685ae91d323bc2d7456391d2158a473c8eb0ac5205e4738562801f205c007445b8d6a08343e4924b08b6244a698c66f0467082c1194d2f82ca07462fb81d09a5b163c301c5f10c0515362cc85e30a9934ae0d881e702d2077a600c20525a10cae29b832a91571a14455449f841a127a5b5c5fd24ad10ae207842a8863103c218477d8a761df2099c53d026508a61088228847b084c11e460d8bf21832305c5f90c1518262fc86088c0f17e430345538a6e154a2a7c5370a9d121e2098486885b103c216442f881e10ba266c5fb0999183e2fc860e888f1044223427d842a09f2267c5fb099d132e2fd84ca89a317ec26844d38bf6134a184c2170611078e2fe81e2958717f491f41dd8bfa0772466c5fd2481077e2fe81de83c317f40f045158b3a14521ebc1e907ad230610a8efa8e03085438048bb8b3a494a425c35516d632542fc85e11a6e34d49558d2b1a722b0c425860b0c1a15b426a92ff0a1e146497288bb1a5e34b4600894b0be610dc2409257119a032c25d484b9a722b0c2f092ab1a5601e42ca83730bf207ac99f8c0110964b944958607118215a42cb924f1a6234bc85f8d2d09de4c5a85fc5f909061c6c2654d398bc217e40fe90be9a6b34dc69a87ef1a714cfe0f5933f030907962fe81e4a67f057c600533d839e16b425d533b82c60dda83ed31508a90dde2c785f1030a41f41bb53398fba4c8a99bc039011534ce08f8092992b34cc64a8d36a66b058c19b45518bce14dc0ac8550a66719e435547dd8dca1e443ee5331a532051c0aa932f815e00a228ac5f90bba1454304532d886e124c22a886d90da231a995c6570d51)))) (q (q (ReplayFast.packedGroup 6 0x3d84a5194af1f5a0a3c2fd85f90aee17f42b381f703ea02cc063814f29523ee429494b11f52068c1f8808717da32f455780eb01a23c3aa58cfad1f8216fc2de85fd0b620c2c18c837d07523f243ed83e10f9a3ec41f38cc6a95f0a3c7e082250bf617e42fe81c71e5a031c05e80b3040e0f8ca548fb90a5a14a43908449295e3b8401694b11e1e03bc02782d900fa20a444154b18e4217ec2fe80eb00c601347c382d30416220c9608231123e19cc7de87511f8952be2fc85fb0a52112429687210116525c237804d00ba3ed47de8f870c8e19bca56c2310d3252ae4798870a95317ec2fe94a501e603d47878ee1294f016407554a58bf617e455c8ab509b22acaa51c28305123e8aa50c5bf0b62072aa4fd03d056a3e6aa49c09925ab524c1684f6185060a3c1448f471ec23d5c7a5949f1ea60fc496a8f630e7e3d2c7ab8f5307e21ad4a5052d58d6a1ca4169887f11024a84482826b07163d3c1898f650c8a4b52a50c2d310fe4a84136826b01320e2478382b91eb1527e7ab8f611e8e16fc2de85b106160c647a783a91eca1f6c1c587cd19695276a4e90011f9e095c7b8549da93a3f7412d8f6ca93b094c1308f7ca937095c12e9086a93300bc91c549788ca4abaa4ac6b705aa524e9f6826ca9230b54a47d2b90461523630886170da9522e21b84df097538f62788e3ca913136c2708e409c7b139427b8e3c8bc71c5c22184ca8853178c24185090dce10a4257535f8bd24d7aa43c4690caa00fc218548583f24cfa9c3c4dd270d4e862c293a0825704ac0538028926718f449954838aae1584301885103a1520601f865508d210ba8c6d18d22a21cec8c4544982a2153aa16c2eb28914d5e22486a4a31f196c9ab507789d650b2835d07704ae092c131906aa0ef463c12e824520ed463e8c7906ca4fb0d54987927d1ae151fe122821ca8fb0454296547b848a092c8cc54798e960e62a3bc4a70a5951d632e8228a8e7190c1c583af28e6228c44f928d2542206c001826ea8e7186c309838b075e228c946888d1036001417b5471a51a206aa37d2a104d54f962c193e4a8db080c1ca546ba79a1a9a8c7c251231d51a633c879ea8cf12f4a32c5a70c05517e0f48406a80703940708028a69314a43b484c70ec1490e2f38924866b145c9a4420f8416083c19a50b3a80623ea457c5950d1a01d40c288af08b105b692187d882af05b4a2f8ac3036207840ab81712165518e2db85b9074d088e2cc8222a8c304cc014447d808201142a740d582da03540b681e303c205c423e545f8bce2b0c0b681b10ada05c40f0854f013e0114014545d89f25042a2dc69928b323cc433542d882e10dc2e7942ca8af45048a2838b226515ee2b6857b08f1515694d8230a65f02e499754538fd62f8aa28c79b06654a2e0f4928aa4df030c01448b9917210720dcc1b924dd513e1e981e0a89b1fec5e9416d82da2b0aa25c1b1039551260fd8406a88f3a640688b2ca88b1fd45ed54439d5a1f9c7555441898e14b2a1fc481097950f64038bdca8771fc44038bdea8732f643f78bd2a86f2c9c3f78b2ca86b3aac3f88eb8a8671bb43ec543184e60e82a14c7b907494d060b89340a11713b42408437211517762ee9428a85f50bc3f387ef166150be59c87fb16654ab62f992aca85b124c9cf88c9285722fc3d18452a7df17749f747138be610dc3894563a4e6158aa14c51b0c19509e07481e0a84b01b423a54238c5e1beaa10d24d1a5d4e862ea84172741503e21b940ea83f15b4305541da83a37d43f88de6a83b1f9c3fe8de8a82b50546f4541b988e1fbc62654199bc6505e3f78de8a82b0f146384bc98b1a2f22a09c6ed052122260af8889264d012602492a2a82301d41bb53458baa120406c87372689503e03a9370a81b05940b18b489793161c2ca8bc88a9317542a4540b88d611742bf54098cf619e42bf5405a80a13325d7d409280e16342ca8591175d50262c185890b0a2ebaa03cbcd0b1e3aa2a02c2b90995500e4638496a803175424b93430a914f3632993cca7ff201c63b4813902608729fec6eb0dda03220c1c1630305151e20b8546a7f71e5c3cc8daaa7f32ce43f88b2aa7ef105c9cf53f5813209a29f9c50f0c194fc61e89258a7df146430653ed88422202213c42702ae0caa9f5c7910fa94fa63f38b76a7cf1c0c3b053e590a24f1a9f1c5e90dd612ba98dc07326354f861d18d2ea7bf004c04653db8b0a4d129e6c6510fa9253e42581ff129d4ef63ad8606a777143c38d8766a75b4d8425f4d378b6a181a4a7d3bb10964f449d281e9129e4ef45b98d37181235bc6b5815f27724eb29ded3db06f64f324a7c1e9274a253c6b48b731a6e30246b7815f1ad64ea49d6cd2326ea215442493e2a7531ee49d4494f929e4e9e5bd87f116ed253e4a78d670fe2358a4a7d3a7275a4f840fd894f27ca173c2f693c727be135444c86eb0b8e1f54257877f082a151446d9283277a1fc468f8d2f1a514f960af88f911fa4a0c42493bd27c70d549d7c37325e94eb69d787f127594f863dc93db275341341e893a8a7bf4f1c27993dd9aa21fc46a653a9836e0e9418793c8a74f4e9c3f893a8a7b735d43f88d70a7b31c6c28484ce9a37017499b494f82be173c29a85f1159635d468d8d250f361ecc1e593750356214c42a9283104e23a440b88f9129e11fc21a93c70fca) (ReplayFast.packedGroup 6 0x139c7bd80c705220b7c296493182f23df41f182db07023db4a5b8f7080f726e465581791efa3dac16e8f6d00f65304a5e407b81da1ad439d82d5110621fc41492a104da000c004809900f6529478448a193723df46558f6b0b7e16f4a548f7f051a3dd47b694bd27e2030c05e94c31e82071c79383fb1eee1bf449888a111013c9e7938f6d1ee20c9c18f877508060f8c1ea8309003a1ea43a294b705a605f44418edb03824ac404654c3829e07dca5054b78f521d14a5b8378a98308047a054bd93723dfc1468f6d1eea02f406383f5297952fe1038f40a97b17ec2fc85fd17da330465e8aaf1976174426c848101a2125c46288c725c623eca5e54b9813e03aaa54cf7d0d9e52a47ba54b785a6227444254a99ed616fc2de829105b652dc1d38f7729520e2465354b78546528c3348f80a9533dac2df85bd0bfa0e9c7bb838907862faaa51c29b05460a847b38f811e124a2441c849e995726e42fc85fd050e09fc7ba8f7f1eda32ac1398277294652a41f183e707e23d047bb8f7107c20df4a5ac0bd040d52a61438f7f1efa18f413f8f6d0e7609dc7ba85fb0bf20b4c441888103824b0448294a9296a3e043b186b30cd21b5434c8489089214a405d81151db6113c7bc842f0f06197c3e68f82a96b0ac41558f091ece52ce029866f046152a67bf873b05a6220c0e0863d1eea16f42fc85b129521a5c3ec87c9295f1fc475e54a98bf6199c334871f1f01528ea518f6705560a9c7c087e31eed528e2fd94a91e1252bc7c082af0cee3ddc38f83e70e42528c30886170f924b22a57c7290ce6528aa54c0a30bf617f415682b11eee3e041f387290ce60b4c44192c10462013402880eb294b040c76d54a380a608c4961887f256d3f9e0828f40995726e413f82870bfa09cc5fe8f6d196e3dfc7ba85fb19de3f9c7c086b30e5232ac7b382a91e12034425b8ac11ef604647a04fe78aea15dc15782ab1fce3dda4dcc28313713f9e1e283e7194a33247b0c37b06b532ae2fe8bfd0ce61c2c49188f1258221fc42094b305a92fce1e58c9697e317ec2fc8ce709ba3372555c5fb0bf22ad455c94a509ca1bbc55d49b99ec216fc2de85f9051e0a24a5189b91fa62aac5f98bf107523f2c1c58cae97e717f42fc8bf50bf6339c0888ab901a23c4404f94a695570a3c14489b91fbe3f4ca518f610bf616f42fe85b115562fcc1898bf10fb63f8c08887cd17f62afc0688cec97e73f4c2fd85bf0b7a0ea47e5838b296232b4556811901823f6c26c8caa97e33b8c7ef8fd30b7a15dc2d8856706220c4c1858f2f0fb63f8c7e781a30f9a52a2555c28f051226e47ef8fd329463d842fd85f90aee17f42b38f11020a027c075804d00b2018c7c48bf3296a2aac7f394af065208b4435842117e224527f3cfe7196d2aae2df85bd0bf215dc2fe856707524fc455554af9fa616fc2de94af076e0e241e583a7192d52be7718fd30b7a15dc2fe85b10ace52dc7ea838507160f843f58fcb07f60c447e781a30fb23cbca54c17d16c92fce1448f11020a2fcc3f88abca78f23e467c4bf187920e2c7ea8fcb07aa2aae188830b0346081a4dcc289051e3d84a5489b9295e2fcc5f893c71555326e2df85bd29712fc65f98bf10bf605941e587f103aa215c94188d311f2031c6758c9b156652942e88481297b180c2ab84ba993704640828f1d09b233825f9c5fb19de2b0408c80c1020a52f46724bf18bf617f45f98a970232030408294bd17e12aae2fd8aab193a04640608105193652f626c8f1ca95f26e42fc80bd157126e6a5494a3051e52bc4dc8fe7297e17e42de85b10fb252f2a5fc5bd0b621fc43f587d91a114f1e2de85b10ff21fac3ec8cc706f64f2a7f3c1ab0bf617e42bb85671a0233bc27394b3194a4f1c47c8903250620dc0e981cf01f20eec1c4839102be01b46648fe716ce0dec18881a2a78f17e468085bd0b6252fc9e354b38bf23404697928311f252cca5fc58d1a1552ce2fc8d010bf633bc27385bd0b624f1e30185d30fb2343267cc583278d26e62fd85bf0b7a17e42d88567137234046778cb709ce0ea41d382f906220c4c1db8ca519020594a598cf893730a3c2df85bd0bf216c44dc8caf07520c4c3ed94bd99fe52ee3f38cfc937303b41478227044a08442fd85bf0b7a16ec2ba85f90aee52dc1db83c307960e9c6538cad1372325c1bd84e706ae0d6c17d82fd047208dc31c80290d9a027c05b87150a5a3c72a5cc2f9075152dea5b94b90fd632d2a5cc5bd0b621f62a5bc5fb0b7e16f42d8856707520be418883130fb632043f58ced194633dc27381652967160c9e3885103a952be14794b4a953528c1478f6129520444a5794b3296b17f42fc8bf517fa16f42d887eb0fb22feaa59c5fb0b7a17e42d880d119de339c3f587d919d952c62fd85fd17d6034465654af851e17e45608ab9295e1fe455754a9a94602641478f6129520f8ca5880ed25aa0b4430b86b50d6e220c43f9017207a4b04950928904d23e6c1c482b5204952c67b094a329520f8c04c828f0bf617e4a5780f301de011c78086b504da4a8443f82d30e42031c29654af87c602642df85bd25aa0b449f886170d6a1adc4418aad202e4b041c49289293f527c81254a981320a3c2fc85770bfa159c05e8207029e068c18c94a901de3c1478086450e7e116c77854a995822abc3f98abca947)) (q (ReplayFast.packedGroup 6 0x17ec2fc85271c9219c639080ed05a9193603685fb0ae617e42b3844908ea11e425387570a5a03b408c810700fa013c783413f809200dc32786cf1e3219342248f37027d1936338841d1daa1cd432684a701822fc276ac6710bf617e416a80ed1c922fc427184f91d2a1bbc7354e498bf617e4253852897e317ec2fe8bf08ce317ec2fc85fd0912193416a80ed0a5219c45f8cfb91dfa1adc24f826d1e3a025ca5346718bf617e427984dd09de3922326c5fb0bf217f439087350a4e3ee477e86b7093e09b478e80970727040ca53413f8092112420f841d0a6a175424485ef0c9a1adc24f826b04da002404e809b126204fc39a8497118a23ac1c9838f20123c5c1598f90827f17bc16a813f092e231497188eb0f661c3c3858671097519367708fbd08de3ee439a82d5027f13cc5f840498c9a1adc7da402b800a0114255865b102a10bc224802b1e6e0122002c21b000a0872024c65b008a12ac21780490d6e205442e8863254220fc1368003027e056476a402b88923cdc02486b7005e00ac110821a80933ef478d80489e6f190c397866928b60872015c449005e086c431886510ce20fc41588f30056190c796c72f1e4f19a434c402b80563ef478dc4631f721cd407a82d48057112429f826d0056002403e80f502b23cec2318f388c9b3ed4806849f04da3bdc78d8009203e24c41598f94827f01142558815085e14fc01580499dc211a47de402b84da003409f40058c9a190c32786150c2618ec0158003000a00bc019804904da21dc4468f27201a3cdc81783151fd60e2c17b4f27895610bc76a8937207652047824ed59daa11a479d4f198412220c43f928d2542087c10d821d000600bc019863b0c26190c326864917e60a1c13680499f6a3cb47e484ab0a9601225f9cf3d206d1b66793827f00f63c9c7c0885d25422fcc36c92d525624b2c96e8f19054a409a96ec2a305423c8a958d2b124dd4b567d882a31f894ac604c826d0d6a0a34a4f46d99f02217495092c30db21adc24f826d001224c4937d26f05420a6c785526f9e320a747c9502d8d6632aa793cbf300f626e47ea902d05223e8c793885d25864a849378fe1056a0ae47c492cb1e2149be35b849f04da3c4400482b312623e22816cbf31faa01ec1438fdf0c92087442e92c3055a0a9c1578f111f123f847edc053126132ae39287c90da52fce2df85bd076e4964655827f17e53f06029822c97e732ac03d8fd3050e3f7c324821d10ba218c96186b117e63e247e0832f1f9e3f6c1988fcb061e4b747f14fdb8bfa0f1c1e28bfc9f832104116867300a63f841588f10982b17ec2fe8c1497e70a1c7ef8649043a217443392c511e2028c10a82ab05523f847888fc117e530567ed8c5f078e30527edc5fb07920f146cf4bf38bf62fcc81694b1195a2ab425b8f4b02323f6a816cfd30bf60e1c7e582fb205a0f2467789d901a200a405d8ac0a05b17f44cd926e97e71acc2fe823d17e6199c33e8fdd0e461c2c1e38be987922fa27e0cfdf0d663f4c2fd85bd0b62007411b8bf3070e3f2c18487751fc61f6c3e686d31a1a1c146764bf38bfa2fac5f98cb6995701ec4dc8cab1fa60a447d183891e4e217496192a11dee3f8413582690c2e002404c82311e220adc7c44f27841215cc2ba85770ace087c10d83ad1fae00cc7f184ab126e3cba655c07b1e4e32aa7c0c209043e086c10e802f0066190c326864925620a3479e4f278bfa0b6c36c8f2710ba08743248f810712329c5f583c3196d3cf67808f3d207e40b42a594869e4f1adc96192a1093e3bdc1368f1700120a74784c9311f211b6616f82dd0bf617e47d6828d1f821924359821d10ce4b143e486d90da61224393852d1f7132ae03d8f091e4e32ac7de8643043a217496182a51e1e0a7ca598f869ed7014c1184cab9ed6032c965829f051a32ac35a8f9a9ed73dac14682a51e414ac614690369f030a3480b4f6b8d9e1ad414f82a519553c9e7e2903920320a343218389207a087435a8f6a9e1301ec7938fc520320a341c4903d0d6a19247844f6ba8de2172793c5fb0cee1d4c38f86210d4d32ae6558f211e2e19241c48f0984d6088410e4cab81324b2c1368f9b10ee1924946821c80f726e42df85bd19563dac03d8f271f024ac47b682dd05460a947ba83a71eee3c241c494b115594ac67b782c705213f9e2fc8f7b9c6a38cc3f58e289edf19dc2fd86bb0e961c7a793cf6b0bf617e435b8f6f07c60b6c7ba82911eda3dec7bb8fe71e12026496a80ed1e4d3f9e1f186b70bf617f404f82b31ece19cc7f380ed01d6013497682309fcf4b541688009291d3dee38185fb0bfa0edc77b82c1057a4a8404f806310fe03ac07682d09edf3dac2fd85bf0b7a3dbc7bb8f7b1eda0b7c7ba83a7071232dc656870519613dee38185fb0bfa0b1c16082bd013e018c7f380ea9edf3dac2fe92b11eda4bcc7ba8f7b070a0e2c1f083471edd4bce7b592b11ece19cc7b685fd1eea3dec1c283f507c20ca442092eda5864bca958c29b294619cc7b34f7b9ed61adc13592a110fe3dd41fa92ec9e4f03cc7bd84a70eae14b2498c6730461228604c949480f702f403d88a113723df46558f6b0b7e16f449882db27e23dd465b80c31e82071c1c48f2707f63dda498c07b137217e42fe94be80f7228465589b90bf617e403d8931297a1b3c6808cef1582) (q (ReplayFast.packedGroup 6 0x15dc7b0547da00e091c7cf54778632102a96ad2f325aa3bfaa37cef304c6408a979c26304be4002976d2b11f123b8c1218f6ca5634ac411f82491db54ac676e82551ecd3f9e3e085f925da4ac47f388051d7d4ac62fc880325614bb63e087e90fda3f9a96ec6b30da9492625b9248a5ab09841318eeca57b17e42fe94b491bb16fc2de88dca56f3dd47e9823f1f214ac64008e2ea4773e6c3e68f9ea07740dc3e6903aa07f40bc778503d9eea1f247bf4f659eae1f1c7b25035a7da0b5a817c7c91e014076817901d0f8a405a819c7c9200540be3e487c7207d40863e48fde9fd73fac7e9500fa0261f1c81d500d9f221f247cd4ff19fe240347b382571f314036125823f1ef93fc67b68fdd048a3e227f5c7c71fc53f262de85b128653f067e087eb29753f0668487f119fd3ed616d84029f5b33f43f58d0a9f3b16c42b38311062632027c0c72f05a53d6e94d8fda827f04fc7e983e51f9d3ce62fe8f391e7b0f0c1e083bd18213ce62fe8f391b0e0eec60f4f398bfa0ee41df8c309e430fcc1fa8fce9e3b17e42fe814f040d3c6e2df85bd0bfa0f8478cc27307513c267ab83f51e953bf67ab83f31ea53bde7ab8f4b07e23d4a769c0210c7138f67fb83f71fa5339e2ba85770bfa0f84159835897e70f2c1e38c2097e317e467f87ed1a012aae6638cc90fd633024dcc05112611b661e28dc6875b0f8414d835880f70cbc420404990be220416a402b813209b2002c9b900f61b64002802b005e086c42e92c32542217c44083ad050e0122338c5f90fe6193640587ff1d89012632682d105aa0fd4024464d81de193415882ad203240f481383e7257919367918f1717e24ada1d6c2c704120a441d6867117e63dbc555864d01de3c7c48f8f0a8c9b1aec7b785fb0bf20b54390871f0cce193448f87471f2e129c7a181190a592aae7b7806d0bf615cc2fc85671dee0b543908aab01820414083847b1eb638f4a448ce695572aac7694ef781da03d415c8ed30e421d34169902107ce403a769c5fd0bf6027c075804d0d7617e438f866704623e5c253944097e717ec2fc85fd20323e74028822d04620ca430b826b070a0e2481383e107c60b4416980ed01ea1c8476946718bf617f4338809f00c603ac07682b705660b4480c83e7204d19c62fe867120323c8c077923b05a20e141c5838907c63fc4813834707c119c62fd86bb0d061c7c390874d05aa03bc07a8f1c875b3eb47e28f6f1f7a247c7c382b5056e3ec478783e701de0b42015c0050db20b1c03d89b900560a441d68fc520323c0c5f983931e464b2c7ce80390bf617e42fe86712072190c10e885d10be4a84440923b070a0e2c1c48ff1204e0d1c1f083e305a61c843a38ed3a8ee40d2338c05d011e11bc81a80f315550e4e2fd85fd07250eb62fd85fd1ede0eb47de8eff0ce20e4c78f46719ede404c9658f99056a19c4811887f07124a8491d43ad8c86087442e885f254222041d68ee11de23bdc76992cb24763b741c482b51de53bde2fc8ef70e421d1c00384a7020e510277bc2d307ce0ae477943ad8c86087442f88810bf617f43388efd075a0e4e04f8392875b190c10e885f11020eb477b82d29dfb17ec2fc84a70e9a51f21d6c643043a217c44083ad05aa3bde3a38fb91e3a4b2c7cb46718d7617ec15b86830e3e1c843a682d305aa0eb6076867080570a1c00286d900f60eb442f8881005603b416a83ad10ba4b0c5f88f0317e704447b1402b8bf617e401582d30e420eb442e92c317e23c0c81e873b0e8240e481a846f0a5d2fc639085fb0d8e0aac38f82b10cce19dc326873b1e423dac7cd464d9f323dac78f40498e4217ec80b90190e761b1c38f8677202500ae01583e30bfa09cc02483ad07e2217477b8bf325860ab41f082af1e460ca47e04049a0320abc804402b87c617e42fe83e7027e193477840058db201ec2fd85fd1e32001414380a30056012429382d317e203ac15680591de60f9c7784bf180f61b6478c8005050e00ac024852705a60f8c2fc85fd04e62fc478d8efd07ce04fc326c64d1ead3bf629382d307c63c2477e4f1b87c63bc41f38f0987e23bda293c7290a4e3c0277ecf91054e40225f8cbf125360eb2024c0ed00920b543948f009def17e42fe8bf3054e0f847c68f4306fa081a5f9c5f90bfa3d64779864d1ff12fc638182c70bfa08ac3398fdb10820b0c79083290e520f841f182d2875b082410f821b043a0eb401986430c922fca338c6711e2e03cc807467187c617e42fe83f10ce203cc783864d1e2519c62fc85fd1eb63ffc326c195040d0126076811500920b52293c5fb0bf21c84394872f009214bc2379036827f0f9c1f58ff680570a1c78c802b00920b4c16a80ef01ea3c7480783e7055a4082024c7350e5240ca015c02f0436219441580a3050e3c640158449018e0124076810705aa01f4394804f1e410126017821b10ba4b0c2fd85f90bfa14b439082d305aa03bc1fa8f1701d60aa40268f088057031c2fd85f90a5219c4293400580f61b6478c82c713720a44002885d10ca4b0c95088f1095220ac01580490c9e00dc09f864d1dfa113477b84a717e13bde7dc900f0d6e127c77b826d1e3a4084004893105663e5a77ec5fb0bfa10742448bf11dfa03b407780f51e3a027c075804d00c624c47cb4efd85aa01f439a80091f723b5635b826c97e3) (ReplayFast.packedGroup 6 0x17ec2f785f90bfa3b447e78fe31fbe1f343d294a51be23b3463c8ec11d423ad469787b30f3606ac0b285cf0b0632ae429885511d2205c2599482810f021c35394b1297a4b52043c5bd0b621f6c7888721010e08f4a58947d1b0a1aac6558f8d200609243228eed08de1d9415c82af1b7e3ea404c845a995752c42dd85b104be091c76e8f9b290e11bc3d28f3b095e3e5c2468e88810f16f42d887db1e220f8c80e8cab296251f43558df504be091c76e80870f4a4fe4a524df5a9623e341248eed00b202142378dbf207203cc7ff4caba03a1c8402e82b3056a0ed445386b1258a221416b8cab04be03bc7894cab9e063c0478286b30c8a32aa6c2d47d24761f341239002985f30bc3e6900304c2091c81d867d1f3530be803947d04c219f481d4c1d8bfa30746c28df5079630ba60ec5fd183a36dc1e28c7c983b0f241e38c1c9e4352c47e78f89049e3f72788cfd31fee098412f824720263bc4a5f8f909c7b4f2c09f4c9ba0521f34812499f8bf2206653e8541950a1fc453744798b7a16ec38a86cc85e3206448a413f800a17f409f8479133e38f477b85411faa0f841948f311e22326c189831d054e0ad41784f119e6217f41f08fd30bf25274a63865304720a9c1a386a71f460a447e586ed071650746e145419fae001409f84791c7a3c444cf8f21293a531c11c82a705660d1c148831f06420e6437789371ef215047a04f219fae001409f84791c7a3c44194899f19360a9c15a834705e20c7479042f19eae3c947a78f471ec6049c1c586b705e209aa7ebc13f133e3d62788c5fd07c23c44a444c9b933e38f464d80048a83094c32780371fee3ea47898fe5071615027cac7eb1c5538f64cf8e3d1e4353447b294b49c7b0c644cf8e3d08f204fc00285fd1e420df41f08f589e430e0c790833d1eb13c867a1823f1e8138f67a5899f88f204fc2fe899f1c7a3c847ea4f31a9a2536271ec99f08f204fc00285bd0aea17f471e8213257a0df40ca83e128de3bcc33e8255047a3ddc0108063044e0c2c18c86a70efa18e413b8715058138f64cf8479027e17f471e8f21a9aa0f8271ec0051f26092477981952579267e95e899f19cf3c8471e4c3b8ae615dc61d499f800a04fc23c8f311e2215dc2b38ce7133e3f8261dc23701b601aa4cfc5fd0bf630dc2fc8c3b1342267c2df85b10ace063c99e8111153600e406384e729ae520461a80870a9e14a47eb902a9e2317f41f08f951fa9339e002813f08f23cc42fe8ce71e220f847cacff9048e097ca604f11800a15d42bb8f95042e0bec7888ff906b6094c12f82371eee3bcc1128f9d06260c44a6b9487143e40a479a8543203d3e562bb85671f2a3f860a781a29f2b15dc2ba8359046e084c2df85f9031e0c7c99e822529ae3ca65178a210fe228a2788c0050aee159c1a394c51f3a0c4c188947d03463ca4a438f3b0a863c441c98dbe9e773fec1238f949e2317ec70a80d102222ba26dfcf0b048e3c4a673c005027e11e479885fb0aee17f42b38fd31faa0f846738347298e3e7418983111fc6068c79794871fb2150c70a811115d20e4c0688f1099cf17f47ea83e10aea17e42bb835919ce3f2c15382b51e223e8c7f0948f071636fc3f58dc69e6317f47988fd31faa3f3c7ee83e1049e09941948f891dc60acc15382b5068e063c7888fa31fc23f2c96b8f2e9e6317f496a818f29120f8419494b105660a9c15a8347200a3cc413090131fda3ef479d92d71e3d3cc67fb8f311e263ea47f292d7824e127c1c582f1a5ae0bc2a58d4b11f1a092c80054b1848e09847cc54899ff2098481144798b7e16f42fc82730752534c23c831329a20a3c80e94b0993752247a54479993616f42df827307520e9c187830b061a0a4423c94a0847718b411d8028a9bf3db4771825d1fb9323601c805d011608f40588c8ca9bb3dd43e38f829c9319f411e44798b62159c6408005257a0654a6894d9256252d415a8fe70dd215cc2b380c7018602f495194db08f239243b354db8ae6159c33e875708ea1aaaa6ccfeb2969534e2de85bf04e60ea4a69830f299d534e2de85bf04e60ea464d8313299d4be602e8059057d326e2de85bf04e60ea4180821719360014a4e8291298e194433e823d00424be2a67d4d10ce317e433894b5100a1fb476153c384ae404a09fc5bf0b7a0edc92c8f39299e04fc1be83b70bfa4f0ca6994d129b20f0c1de899ca9b319c454054cf9e720edc2ba8577299e4f0c1ad8357042608dc17d80c329af02cc01453c38aea15dca6a94a1061a05540a380b306ba084c9e154d586fa4af2a69c5bf0b624af455454d18b7a16c43eb54cf8bfa27ec51783c913413f5e61c841718653de62b985750aee159c7bc8fd704a63feaa66caa707762b82a65c0d11e0d3ce62fe8f3929962fcc36cc6d91885532e79c85fd182636346bec3c91af953269468910a98f53147e78f6d04823e22a62d4c51ece094c7c654c5848e08fc7b854c19f263bcca5fc67d297b017411e54bb8d6a09b29fcc36717c13ca679882471e5140e62fc93f91669401681c8261200952de1318edaa96b17e4a5a86711d9a1fe476054b58bf252c671d8e2d0fe238daa54cf431e82090c76c52a5a54a0ecaa52c5f91b6636a43f88db6a9473f54a4fc3fb1e95523e24f88790d620ebc1c4838b1faa0d1c7e554899e86091c7a94f618aea))))) (q (q (q (ReplayFast.packedGroup 6 0x21c1bd85bd0b7e4fc41f18005046a054c1088225044e0c2c18b8283050a098c0c782491f163e447c38f9b071648ec178418f8aea16f43be813f010e0dec0c790130cfa08f4353802108f218e20c7d01d031d0cc6769823c831f15dc2df813329a204fc043837b0b7a4fc460e85270bde0cc40c78ff28bdf063c7f743318c8a0cc2293c5bd0b7e04fc9f8808706f630747d883fb1e8d0cc61f18331075e0e2c7a783fb1fd10cc635a889f114e4a84962891504da492c1c580970e423fb411d86a6850b3bc47828ee11e023b943e6838b05e1054e9588291054e0a1412a8ef11de63c140a98f00850b3dd430e8f76846b030409f808706f600142de85750b62159c14792b10426035c33e8651047a1a9c008802129b61b7c377863925461df41868c8081af035c77f82551ef9035e12b94b6818304fc043837b0b7a16fc9f882350182035c7a585bd0b620fec7ea87d71839035e11a8feb018308d41988527027e021c1bd80d7066208d41c085bd0b7e4fc42fc85b10ace1f5c60e828507f63ddc814831719023cd4060901f0a8650d475a4285827e021c1bd800506d20c5ca5040d7904a08d406b82850b6216f4043813f0fae0fec1bd85bf27e200141b48f571e8e17bc185838b1e9d209611a83310a4f407414794dc850b16c42de80870fae00142b98575042a09dc15382af1fe21a24113830b050a1df480e899f0c71035e1988235027e021c1c0837b000a16fc2bb8527049621344128f7701ae3e4a426c13f010e0e041bd85bf0aee3dd47c880d784220894185831700ba04cc11e80d704ea08ea412c331046a04fc043837b0b7a16fc9f883930c3a0aec160805d10431a0c11e461d8b7a16c414182871f061f6c0a98f7e81af017411e808b0d0608ec06b82c08a4f04fc043837b0b7a16fc9f88f7d2026408c147861c866308d409f808706f616f42df93f1000a16c412b852706620fec81187d7201e307230ec5bd0b6240ec3ed8c1c8a4f001409f808706f6086412b8527047e08d42de85bf27e252fc1b48f9f0b7a16c41fd8f930fae1f1c60e4527a56e52fc8094235827e021c1bd8005063208d47e992b71eea52fc9e14235810e0c6409f838106f6001411a836907f616f42df93f10b6207ec061808b0726017415d82870fb2149c11f85bb9eee40f460e45278b6216f43ec8f93201a30721b4cf41066308fc12b8f43297e3d7a11ac087063616fc18783190efe04fc1c0837b06be16f49f883e31f963cbca51806d0bfa0e1c11a868b297e3e241988d8316fa361c60887970b2a057c0c2884d0f5508d67b680331fba190c980881a841f17ec2fc846f021a14ba0a9c7cd1839021e09f8005010e5274a63867d029601749e5823c8297052c0a98f6d04b23b8a0a9c25f04a63b6a0a5cfcf1ee209547764087851e021a05bc46f011d021e0028e3d1e2204fc1f18087062602dc7ef8fcb02960a0c7d1414b8d6a0e2c13588790d624bea05bc087062615dc2df831d0266001471e8f11044e089410885bd027e4fc40a58153041e08d423c83690cfa08ec34192d50ec602dca4b4369881e089c11282110c721e3406392a2846b103c00285fb0bf208d400d80b7013e02c411e92a30a5a19f4341879325e64014293836904c240dc78f90310f9203cc81c43699fca40cc7d4838b1bd908d611d80290d4e017496a420f829604fc153840282a704fc10882271c7a021c18e83130aee16fc099814b0816159c2d8854f044a17ec2b985f90506054c02e8111047a023c315867d047611cc3ca80b71f9214b20a9c005027e08441138e3d010e0c7418985bf0296159c2d8854f1e2216f49f8857325aa19f411e86a70d560084031847908ea18e43a8878b05820edc0a994a506d23f947d4818f871617ba0a9d03304be40ba0a5c087063a001471e8227044a04fc2d8856702a6153c0c7814b29623c442de85bf27e216c4141839305760afc1db86770d56102c3ec81110116083c8198df4841f16c42de87d9048e40341b494a4831f530c09f4153829652c406394808297052c12382491dd9052e7c6825f1db9030623494810182024a043c0051c7a3c441138211027e0f8c2de85750b62159c043853f1f3a2494640877d081e054c0a5818f080608d41079003048e3e6a11ac5bd0b760a9c15a86cd191a18e433e92d4841f52c4a3e8d850c8a083c7f28f8d0ede09243c28eed104a11a4a4089190d5a122439086da841f097c1238f8b1dba1dbc234878501261ab441280ed0e42221416b418f8ace16c4492840f0aea16f43be8c810a7e1f6c0028f110b7e04fc9f883e31f9e3f8c7ef8fcb0f9a19143b78c1d0f0a3f5449688212586229c1d7838b1f4609dc13a82a70c72320c7c48667009a0cb411a4087800a04fc1138e3d08060edc2de85b10fb63c442df93f11b7e021c61794a5000a16f42df813f27e216c43ed83692006199c20585ef031e083c75c45ef8bf250746f8420fa0061cfc09f840b0cce16f42d887db0bf217f40c78c7d1d8a3b2c69787190eca4a0c26a93c6831f1cfc2fc85fd031e31bc3f88c78831f1e6c3d990070c8a00140b28d2f10aa216c424889512a20ccc19b820f0fca0bbc3b782490d660c8c77686d3026a063c489817f132618721b4c5fb0bde17e42fe83691be23b3463c8ec11d423ad469787b30f3606ac0b285cf0b0614d46554dbf876e) (ReplayFast.packedGroup 6 0x17f44cf48dd938227542df85bd076e0e9c1498297074a237448f82e305c216c456e83ff061e532c8238f6516712b7656e8db1175f201c6da4add93923c2c1978f129383275448f82e3138127562df85bd076e0e9c14b829911ba247c17182e113a60f2c2fd87e30fea3c8c6ce80d115a9274e3fa85fd0fe231ca48fc2e305c221341db85bf0b7a17e42fe891f11ba0e9c14c82970526274c4ea8c6b0fde31b24eac5fb0bf20f2c6d28d9b15a61c140688f2293a717ec2fc85fd18e22cb474c8dab01a23c2c1978f1307fe3c1a48fc2e1076e17ec2fc85fd123e31c459694151d3236ac0688f61053a0a4c787491f85c60edc2fd85f90bfa247c6148c6b18b60f1c3828c171ec20a7c1498fc4923f0b8c17083b70bf617e41e483cb15ba378c6eb8d7f0e0a03447b0829f053a3c8a426c3b7000a16fc2de85f904ce0e9c4268389123e348a4e6c8071be5247e42680050b7e16f41db8267074e1a241718389123d24b63fa8d80923f34943fa8d28909b1a24426891f1e2e1a2417182e10bf617e47fb892d137a511c4e4c9c101a22ccc4e2c807166d27062fd8e9f100e3a8a4dec2e30bf217f463b8c71133f201c63d492d8d1216fc2de83b704ce0e9c496829f0fc64062496c3b7000a17f47b08f91065e24b45f48c96923f1a2417183b7000a17ec152829d20323d847c8891f1fee0cbc4968c9f194a1c1464e492d849a09041278ef11eea0cc4809491f8d1221361ff8f568d13021c002884a8ce30ff47b1461d8bf2054e7e08d0c822f3aec76380c18fd63b22043c0871dfa021c673808707c617e42bb85fd0ace045c1038f1d0346030400283e3010e054c14d82ed007216f42d8899e88f31b3431c419180a65242057c20b123d021e0608191015e00140438113022e2132043c0af010e1a2404380af000a0f8c23c80c1032216f42d8861d182219c223cc5bf0b7a0c2c23c484d9e863b64a548251254e3d7a117c22f05ed1a262df85bd0b62072c186847988f20e92338c6711ece3df41288eda8ce319c476e82451dfd19c6121825d1f3116ee0898d1a8aeb0174045422584aa3b62057c0af0323021c0c8830f0449149e1b48f4a844b0f8ca6740d781ae537a0c8c5bf0b7a0e9415383a8815f02bc01c804325da03062fc85ba815f00141aa8087070a0f8c2de85b11e1219c43e087d90fae12b40e38659102a0c6495b83f507663db47978fd9114600cc3279470810f0f8c33883e30bfa064404383e1067a03042fc837d044a081c08282e5038e02e400280af022230ec2df933d0a4e0afc38a8719017e04642fd85bd0ae616c42b387d90fae12b43ee88150e960c643c584751fe22ebc2ba8639138227244e289d3137a41dc4e6457593b21fcc4ea4527842a09f43188028844b0f8c04386710b7e16f42d88526818317f41f1819107c2021c1be80050b7e16f42d880c1044a045c338852795521f5a112c0050bfa0f8c0c883e1010e0df4060833d1e12041405f8671000a16f42d887d90fae1e4446086fb0d760afa060c3e30bf217f417682071e11021e673884d0b7a16c449680050a4e0f8c0c882250b7a16c4043811729420c543eb80c08a4f17f41f1819107c2089417e82a3053621342b985750d122fc42938217000a0f8c2de85f90aee17f42d885670fae0c5432c94a1022e081c17681a30dd61b7401c80c9004a18e25f8c84d0b7a16c4496c7d90a4d21361f18191000a16f42d88bf11dee089414d892d109a010c11483130cba1f6c060492d83220f8c5f88ef7044a0edc00292a712592fc667385fd07c6064400285bd0bf215dc2d885670536045c1038f1d05da068c01c899f933e1d64a3a884c933f1f64060484d909a267c7be82411f31267e127825b1ecd21367c69001048a3dc20c8c153109a264c1f18005133e3d645f8819503223bcc79a8bff1eee095412e8fd52046045c1f185bd0b62304604387d90ce12ffe00285bd0b62159c0219291063208a4492901f205219742a187db193635925f8c5f90bfa081c05c8111022e3bcc7ea946f04aa3ddc32b822896fb010ca3a499f87d22136002884d2011264e0028354925b17f47ac8f411ea60f8412083471e8521362fe884d181e0eec694484d87860ef45ff48258d6e09aa3bec76f05ed18762fc85fd032a047410345bb8b761fcc2f7c7f919f916ee2fc8d011016342a293cbf10ff220146864479852a0ea21d6c1ab264d0cc632b8285807a08a2112c5750aee17f41d6415382a640241f98ff882a70fa41f68ff6827f18a437d40c187c619c2043c75905d9001600282db05be030404380c1000a0b6c16f85f91fce04fc76587f91d7904fe2fc87f7101a3b12060c0050b7a16c40604131896e2c52060c28d0fb1021e7f385f91c5a38ec3fa8e32800b00142df85bd0aee04fc9f8808706f603040a98319061e0c6c09981312562035c109867d0ca608f40088063050a08940c7878b05e20a1c19882550b750cc68178c1d1de50bc677882551ee90a160438153027e16fc2d8823587f62aa2098c08702a60c6c2bb85bf061e04cc18c80c1027e0dec1f180051dc63db4a6f8fcb1e5e090c3298f89293e19f411e80630022084c0938fd31faa0e1c112818f0ed604c417b422585223dbc1604153827e021c1bd85bd0b7e4fc4a688153293e3f547f58c1c831f09dc13a823b0661054ea6880c1027e)) (q (ReplayFast.packedGroup 6 0x3de69a6881508ed3dde0fb814f24c93dc62d0803908020d6c0898f6f80ba023a7b6cabb00ea334a7b3d2af0aa53d96108831e8b3713ac57e41518b3605427b1d26126613d860be80f89eb3030c9c64f3d8d1a1a3c5584d87877e0eec6c343b99e7a0ee46184f57890203440e7936109753c660db87b91e313d1e1dd815f075a0e8c0924e218bc2165c7104f43a2ca458c1c491369e77303c6ae80d1159d3cde2cb85509e6b06dc92c4f319e6247548fe838b241d3cc679891d3070e4732798c391071247ea797c4110a7215fa05dc0b1017600a2792cbff0b364cec0a84f1f82ce04ca78ec5650ae2068278bc23b04793c4e882920b0a86484a1dcc3bb07713c4623d84750caa4a8a787c0591e1700e40474f0997fe179c2cd81510cbe11f42174f078366085c184863324c12c4e27a84f109b62c4a437c5350baa23a2229c5910bb2105c3c0808390de114a040c0810002020a782c4ed0d1a21ca781c71b27353c060d5939c9dff0c9c18f877506113bf613c8273019105460a890c2919b4d749c743dd87ba233277bc1e103c616e4a0f46b9a532051c35c4ef382b2072a778c71b08cd32063dc925b074e09e4064454787b64eda1efc5e10b2e0564640417382e60f7c56141718baa151a094c171025200a21dcc3b9077a307a772c2571e6d3b8e2ca93ae90e7161443940d98b0a036275ec5951d7908ee109823a97e70f045f94ee184b6526a76ec64328fd3b6e5e49406873317841cc421f8cee51e2104c209043d13260b484c89db3178476843938b2e0e4a112c1f904493b4e2cf946c899307b484240ab8b9a02ac2644ed183fa49c24a4c4811291252e24085d912953af63cc836b0f5523fe279849b11fe33e271ec40f0bce38860ac854e9283250440287fd14512506515880b14f90f9e4a083e507ce450a6fac1fb05c2102a4f5c7f114f106760fd814f033a044c20549db93b627aa4f0c1f70449276e4ed86d113c12ffe2f38bfe9baf103c20993289b7f165c2ed89249b37104c208851101ba13326c2c40f082218b4312859d0a421a9c2394d6d8f7e1732692c5ed02b21e4c9904ce78bf61bfa655d23123de1ca49194c9d8c6218949224c9b8b96072a56ec5cb0fb127262918adc924f41ac4e48927232a095483f4c9785b64f2a646c07306ed320e2e585b703f6072a1cdc39b0b99316e27793a098770f5420346ff8bda104c29c86fe985f1ee42e64c1d87924e4a60ac5091823103c20993e297ff166ca244bf18ba2136424090b319f123fe46588fe95bb103c20880890b4211d24eac9d510161fe454049d594521fc451749d38dda1f524e4d06b211a466c12191b28c3b18e4293861d0fea2a0431c499f8356264e9f281d0909b17b437fc7b9036e1732344c2db2119187631c852714d916c61e884068a4f201c3f78a70895b286c20b8a1e873314440fe860c8727176c2a743698cee1b0c31c42258bc24b62107c3170395052e1e888c0810f021c4c940d78bf23f0430e8d0b0ffa3402043c005041e035c34494c707020dec97680870b7a052c42684ad129e149a0a5c5f9279e4f4a06bc20f000a16f42d8836901ae052c7b787d90dfe21320a5c20f06d2035c33e868902960dec11e8021042616f42d882250fae1e2c3c887d9263251aa112c20f06d2035c33e868902960dec11e8063000a213437f865107321d5c1c986c105820fec7a082251e9521362fc8d7b1aee1fc46b646ff8a3a40f481f8255204114761788fd28727083c1b480d70cfa1a9c0028765133e1bfa1b4c689041e001402e89c906f60e04a5f823d0c3e18a43418369109a14743b343698d1227241bd94bf07260fec153820f010e16f42d887c10fae0c3c1b48fd31eda3e8c7ee94731f95147642687610dfe147428b80928727017434489c906f608f4341862d0c52084c1c9484d8bf2274c9e7884d1add274e6bd8d770b7f1fbc6b94393841e00142df85bd00720e4c16080a3005209f417f83a493931a24107949d279652fa4e0c8c1058126f6008801b0191267e33e8651073212aca6d492d999233043f88cc4902b011432d8814923f0c340e548dd8e321c5431c46719c4e38843f88e22841f021c002820f05c2212a107c20f05462374338868891bb083c15088dd000a1a2417183fd125a17ec2fc891f1e0d24b634482e311ba00142fe892d0fea302a496c5fb0bf217f4635870518b521363f587e91ad1083e00280871096237410780050bf617f4171892d133e3fe41aa884d1f260a7c8138c0b0e0a3012496c20f11ba00141aa892d109a3fe44cfc3ff1eb124b617182e10bf617e49378f93053e409c48fc91f0e0a1fd46aa491f9aae034456548dd841e00142fc868905c20b8c46e891f07fe3fe449683551ade21344e4926e925b17f4607491f841e3d6446ec68905c200142fd83fd0542237456794cb1ab923764de8688909b093c120824d20463ddc1988ef2841f021c002884b109a0edc171891f11ba083c4cf8f6113820f241e5892c93830b8c4e9499f853e0a4c3f18fc4841f237448f82e305c2213400285fd041e0a741498f0f1392303a107c2e305c20edc7b0899f13822fa427389d507fe2b7417182971f723ea47c3832f194a09341278ee1041e3ef25f4cae1078a2b624ead4cb052e3d1a4e0c5fb182a37724cfc5fd133d237648f82e30bfa275446e899f98ee) (q (ReplayFast.packedGroup 6 0x2124469883511f21c0c07e8603058e169c3b284bb2916145c2b08bb71dc633626cac1ab01a21fc46ca8d2f039e057c5c34d9589ce1fc42c6885510ae4a0c1bb88f711a620d447c870301fa180c16385a70eca1d84a4585170d16365475e8bb6a06316340d58a8301a2139c5e0815f039e4a0c47c8cf917e311dc73d4a8389ce174430188f925064b8c9c041f58fe2201c3fe81f51d9524ee2e8938883eb04143f8880b0ffa07d459c8e3b03ee2f940af8bf11d4a24ec74685d109e64e7249dc5fb0ffa1fc45428a83036e17ac24185090bc64d0c73384f91276212447e8cf91d7214dc2149030a687142424185e30bf610fc24283050dce109492843058c72499c1824bf189ce057c3fe87f117e216a49ce4c858b52180a0fac1050fe21ff40fa81f7190a17449a15381890203449c0534396722f94279815f273932160fa81f7020a1fc43fe858d0bfe2ce45f2941d1d1a057c0d585eb26864ebc5f88ea50906142421485e32746399c03a8c8510aa4ede0e780cb207132165428a83117e21240c281810f5204d422b8459086a10542428c850aa52fc60af87f10ffa03445f881cea75f13e473393a3838e088a9a1c7f103ee1ff45f2815f020a2ce475c85cf26864e769d88d0ca6871fc43fe84e709f23a947338fcf89063c0a5f8c855109224ee7718d0c8fbb073c9bd85a925c623e4696437790ae4a0c46988f928cd07d63f8880b0ffa38ea082c7fd020a07ec40587f11c75041608281fb1f9d0416244847703ea202c0fd87f117560ddc6c6815f145a27544038e350bda389c3ee81050b8e1ee49918dc703560f144c984d509b2178c70f41058fe207ec40588071c6a389c2f687dd145a275424486bd0fb21e2c36786ed0dba18e40828bf11c3e2514221893a86ef07ec1bb8fcf8fe2202c05f8e1286ef07ec0fa87f110162eac1bb87fd0fe2202c2a38e3a86ef1fc440587fd1c7612241bb84778f2605647e787d486ef1ff43f8880b1c7617442c68e2706ee381427584170c0623ec463869f220a1dfc3ea86cf09290dde40587f11c4e14d46e381ab02be1ff471d85ed145a27544038e350ba216342ff85f70a464d0c3ee80dd1c3e120426c860306ee23e447d806d11d61a7c3d686bd0fb21b7423b40dd887e037223bc77f0f1641dc31c84150d4211da9c9c07906ed4e461818132834f069c0eb538da8121a9a9bec38b22794d7632d92a2a6870dcc66087f119914cf63588918a67723d4438533190a20eb2994c165077e07526c3c3c31b0d4b462ef92d0a6431e4c77c523185f248c298cc24913714c061f283eb22893d8e05c8f62a5f7032c92e52f387ce45b2976c217042a0e82692c0bf02b21e4c7e78d2481bb037438d893aa5af10dc26b8454a5ab0b0495ec06304794ac646a885b039d4a46111831b0a994a1e0af924d039d49be02c8028a4cb03cc8b8525982be05945c2525396462c0420b8b0ca48b12949cb5019a50e03fa779d01903a518562f38ef285ef0bdc30a881aa47706ac60e52338c9e206a918c3db286102860508486a2cb105c8b291d4a3fb2e3c26b8b8aa3ab135c9c851cd88462ffa8d9c56f0b99465629187689afb0f2c6be51659ffe41da882c41720ed40ae240902aa16732a43478dc8a0ef161c2ea8544a06f03442409036a0d70a0c7e2442b8cb610aa81fc435102d1e463c8878b0c7140f624080d1205540ee2879240a01b167480650398e36133a81bc1d526c240aa365c6cb090d40ce26e8492a063499c2e6455d81a212042ec85f703560eec3d881d30ab6214c2ae88e8a05f034407e502b89ba12ea814c4ef09024e8a77cc5971df1224e2088892a04f143c6ae502589de040213dc7b9074e496c13d86faa04720c407f5021906203f224cd3430931407e20a8392a03b165c23e8de8919b231c4665019a50e03f22adc5f70902034426e8f57039e156c807c8e910a540362858606a00f19443525005905601f2801c0d1039e4d84a1f5001a8161aaa20fc4a9083d3ffe46988e08973120497188eb0ab612e27fdc05504793fe6312862d0d4d3fde31686330f3e3cba6b6c6330c62104c6b64ff38c4a18b43524ff185c6102a439c07709de1a4c4394a8b96ba01dc545466380ee42e2025c04b0cc53fbe20b917c9fdb01d46544feba31e10aa63fc1ff0815223e0db85ed0f7231fc1fd888f208d3fa600d81b52661188e23786ac8c43188431187be9f9f179c2a992951f9e4dca7f3c61f0f3d37a62cb8ef926760e4a24dc6232845125624a85a7093535fe6bf83c9078a36aa6bfcde9079635fa7f2c56b0ada0d627f1c07320c53f8623192529fbf0ba42054fdd8ee61efa5f4c0d109752b465f483c907962b427ecc05901153f5e5e88417176d3df63cc8f7c9fab08dc1ad4fcb8cbe4df27decfcb1f790d2e0af93aa86930d2c1a4857e9ecf179c18c8f668acf159c2e64fcf8cb2196c2a94fcb8c4618bc37b4f018bee3c027e2c0a301913f062f38f67a52a3d9a7dec6590f293ee67d18cfe9f6321544248ee29f5311142694fa3a7c23b8a7cfc5e70b993e7623f8f029f37237415f4f9984e60af207bc83501ed3e5e38d84d0815302a41614f9381ce00a27c8c5b50b92072a7c6c2e908053e2e36f86389f1306cc99e4f8795c203446ee4f8385c6101a7bfc35f17cd3c0e2868f029efb1e5c6d8412983622b0c0f0809f0251) (ReplayFast.packedGroup 6 0x139c6968c8d11f23a4e6508d0b079632926cfcea30fd63a826cecb370fd62cd26cac5d30b9e3ad2677cb2f1b5a340c09cc07319dd01c60388139030133be1b3818499cb240c41b88fd1092057c2c78073030a0d7c1b384031b5a0b1c27e810083eb034427388f92506057c0fa85a9039d07d62c7815f120620dc47e884900e607d46464ca5a5c64a0c0688bf183aa074c2b0929c8dcf057c0ea454d8e3615342e38509262e178c20892670dce12bc32a87628a9b17ec241850923664c5a0a6c3db0a9a05325f3c06b265d2e1e33f879e94ef1a8c53b4b4f882e48fa56cc04320d529de350863894cf14e49eb4a5ba7aa0c7a520c6eb0a2e12ba507c2171ec9270624184ce932f173c2a248ff89fa139c6ce48fb89ce40ba475c5fb169d1c063f88be48dc31e4c2f581590c03154c2c6c4ab0fa9153611c82c28a0b139c9bd430581a20c1225cc0ef21cd10ce2f581b70a6e056421985528887051c7c44305a6f6158425f41f59ec20602003c075000d06d6241850527350416403880b0fe206d471a81b503ea17b408287f1100e07dc22185fb14f229dc59984b90f7206dc82687d90cb2153426a84f309f23a1c73084830dc210fc9d1939b0b9a0c1433b8565102a11ca2a6c5ed0f721f648268659036e15341e8827a8a9b06dc3dc8bdf0bf617b424185cd111e4ee46d8836b094e3ff225cc1b50fe207dc4038bdf02be041459984431bde06ac25c84f309f23a1c730925d0196073c42a88491dc6341a25cc807036a1fc40fb8bdf02be0414599854d1d0e174425c454d836a1fc440380c71ae9110e0fa81f7036a04143f8880717be2ccc74f815f09ce110c2d484b9a762341a221c0d109ce057c2c68a83039e3a1c94184b511f210dc67c8e611d661e4c2a641b583ea17b408287f1101616342ff81cd036a081c4ea8a2d15e612e43dc81b711321f6470986cf0dca1b742e884f30c0623ec4638497092a11fc24084151c3e2ffc22187011c4d12e640587f1020a06d45798a2d13aa07d425c8e1f0f1e384c27986008f1f17b437584830a1249442f18899231e4c8a300c80b0fe206d425c8e1f020a2bcc4ea81cd0bfe081c0fa858d1c26174430188fb0d3e18042e3878f1e06381470987d50efe3c248828e268f1f171c2e88a2d0d9e1f4437281512646389c2f188ff0e03105c2868e048c0316342e8860311f6231c2e885ed0fb21f5c367877f092e125423f841517fe389c9d08e050b42143421f939b043e11ca25cc80b036a1fc46e381ab020a2bcc2c68a831c26031c42544b590ae4a0c46988f928ca12ea221c5fb0bc60c120dac1f5275207d42f681050fe212d40da897912ea2c6c2fd84b903ee04143f881b5152a12d458d8ae112ea25e40fa85ed0b1a2c3c2e884430b8e180426a85e3267118060af860311f24a0c1718f03075a2c0c1db840315820d7c9c94443820a1fc40da8b0f0ba207dc54a84b5163625d44bc81f50bda16343ec87d70dda1b9436e844309aa13ac581878b128a18e435082e30ecd110e0af8ae10356180c47c928305c61c6c1d681cf076e032c4e041b5896a07d40fb85ed0fe206d45cd8a0f142237742fd844309731bac44c84830a1249442e185cb0f1d110e0af87f11baa17442799030836b12d40fa81f70bda1fc42c681ab036a170c2de85c70b961edc22186eb0faa1dfc06280b5018e071c13e88eb02be1c0426a860109f212bc20a918f0972151446d88e32506208c0e7932701e20edc7bf81848973304425c85e326be29041118a6691d71bac5e38999132e1424928878f8bc6463c9af47018b96171c0d5815f0e02032c9ec8a5b14ba0b8c3c78d2f264e367c1db817517ce0aec19d823728c11e3e42a88491dc633ba380c15f0dd6073c42b9283106a23e407e80f919f20b1c03a84b90a12169e38d87648973393c1118e9288871c040da85c70972032c2d38bc71332265c171871b09a6110c99186e5279a1d822d3c1ab0b1a057c2d39327076e1e3c2e893b119de4d2c5f38cd906be50423c7ce7126961c6c72384d319ca01d4349843525de3b8a25cc1b50b8e06ac2c684b917822f1c2e8860311f223f494188bf039e15847818bb716ce01dc3498456897316340af84b9039d06d644c81b50e03135427984f91ce22f04723870101963bc2380c15f0356073c42a88491dc633920dac5ed0fb21b743768899035623ac065878f1a5e2b645c38bc705c61c6c1ea85fb05821c0413e84d3036a46ca5c3d381264d2b666cc8b870ba2057c9d88ca491d706ac3c78d2f039e074c0af83b726862e1a3c7c8990b4f163425cd28311f2180c67c85d117e112d60fa81f70bda04143f8858d0bee169c5708a950356057c6ca87ad0b8e12e458786eb0faa1dfc0e3878f09aa180426f84af160610541118b250a6a151446d928311d612d40e7478f82be2b840d58793164a264c1db934315a112e63d6815f035625d44bc85f70ba2120426c860311f223ec94184b910de0b8c69781cf264e1c0c5928ad901960edc161823926461b943c787d49b2b06ac44c8b0f0ba2136430188f9250634bc993938115b1169e0fa81f70fe2139c0688d951736057c9c485a7039e16a4818538982be139c6ea85d120634ec465b4d9581a207d40fb87f1035640c437587d50efe36542d381d327030edc9a1c37b17cd169e37584e70b1a215442b928306ee)))) (q (q (ReplayFast.packedGroup 6 0x251c4cb41a58ffa1f9c3fd8ebe825706940d08059007604aa533c1fd1df504a60e3812894c7065404540a9815209f230ac1e90c2911f62cc847c8c2b06c430a407b848e01ea364c6c904f9296e2fe81b114cd289e0d8936d03b928262f08606932f444c88b8261223907860d881e0928f251c12b825322cd251e8a6825b22850cde3cd8336927317b49bc490385be23743b048fb9fae2f02475c6510d5522be0f5933e8ab323e42ac48998bc207fc305489382d207bc0f1478f83d62b0a3afc44f08391b860398fec83eb296c19141d383560eec0e9414983ea04140a481f7144e28a4300878f1de116962d283c90776387a2d2cdbd078637722c5cdc70e0a37022acc1d503a615646424305a5c64a0c182437790ae0ddc4698557097d07d60a481f703ea041437085a509ce162a2d2c105029207dc70d87f91d45162e08281f70b4a162c47c8cf9084a47343fc91b28dc337cc3fc8dc28c033a744028f7e8b1703440d5923b0b16074a2d2d283247632942c5c3bb1c7115364008bda8a2f05e40a44509836e3c1a1dccd87077105c62c281708a0b040c787418f8426063a25ac4fb115d120e2709344887f17b49ac442989c64d8a213c58526a5108e26b932c839f20046f54149820a05245f18429084e108c0a48505020a3b2427e81cf250623e467c934d1d6d10a62118149205e07342ff80ed040e057c28281ab020a399403a84291d6e173c67c899328ba240c1db835f106e4f12214c6e1084f108c08280c0884705240828be30852052428285eb020a163c21188990dd6171c3ea877f084e290420a8eb7090621644cb442782be041453f8a811d6e39943c785cf128e3a8a211c58f029214142138429029214140d581050bee3b3475b8d950f6214d42418853250623a447c847f087e139c21144839f9e3e2221fccf90c06174c75c4429829204145f181490a0a04142c793a3084e29fc5408e650f1e3e2447d8ea2884f04140af81ab1d9a39942e989471272367c47c84830a124a0c9db4181879206ac06884e7183a520c25a41498fea14140828149030226444c78bdb0f1e3e245e1928309ce23e467c81c7179a088c5d984258b1623ea0c0c1cd0bfe03b410381490a0a1ecc3fa81ab020a17dc0af858f26ea214c42a9283109223e421281811d5e14d42e78cf911d224e426a84e708fe397c677843f0a9a50142018d0306be4bd20c0c7f5020a06049a68e5e83034dd442a88490b1e057c2f58075030204d43c98600884b14149ba88530d3e163c0af8149079206ac2f5810511321bac2e387b70f6a1f543bf80c50f26109c28b8a4118221054212899714c61e3c31c8e8f0d420344273875f06ed109e375842724a2463c2184427a50623e421384f911f6264c74744279ca639342738cf882931fac28283c90f6606ac0e685ff01da081c08285f70182367453d815f0b1e4dd442988552506212447c84291cc6145c0a48eb51b2a14d467c88e909ce11fc211cf031b3d052621184270446166405a81350292224ca1281808853216c4a8928311f2215442488bf0b1e057c08280c10fd607d42f585f709f201d449c81810b4a365409a88fb1b3e14242148d0f0aa615a420a931708aa1c0c2afc55f0fc910a621484830a12178c53e8a7b0f1a23ac31c8db3090a1e6c81f48eb8a6e17ac92e81c311d523ee27c80d1206114160fa81051be607d40828b9702be163c7b087eb0fea07d42f58105141637ac6f888990dd628242e387d50a0a4e8c520877f11b623ec6f04f618fd61fd40fa8105141637ac6f88dcb1ec22822817c4fd09f239820e7cf8925f6073a504ca090f1e37627c4d02f1d464dd45e141cf8356074c0e783c91f1149762fd85370bd6172c6b6850906f6110c0ac8a0f016a03140148445090a3f743df923f8ef60c8a817c0d1035630740e78f8982be2f8a0fad02f0f7207d40fb8105113248fc3fc8f88a47f1ee444c8ef0a39b3adc8e68e64a367388c8e68e00897b034495884bca06310dc25a502fa05e07d40fb81051efd40be0fa81f7020a20143f58e389ffb139c6524f899de220347644f7f9c6e1fe47664f61886e137c2c7815f00ea03442828f7f26e220c47b04f7f8b1e057c03a945d01a216a4943494789ce03442c58939086e23e425a92e3128d333e55b8075199d3d9655e807519a93bc671c87f51c6107d605f81f49d3b38e43f58e369d272cbc4008b349b3b2f8c3f58be08a0b139c94192e3194a1f8c28248fb882a265a0fac1cd0bfe081c08281f511f63396a228be291f74f245f187eb111e2f820fac1cd0bfe081c08281f48a9b497415281b4886710cc40087f51d4910ce74f87eb1d3907d60fa84330f7203062a688010181153676387f51d9910ce2f581f507a206dc1d282f908660e9c13c82ff11f64bb4062854d19de17ec2418a670b9a00a42b8856f01ce339492e82ab012601aa677cea30fea3a6a672c4831f5115362c7815f09ce03442a68603058e16a42e98403039e0c3c1bb90470e663b1a47dcb370fea2cba2a6c58f02be139c06888fb0c0620c42d493468867163c0af83d111fa212467787f51a16339459b41f58b1e0f4497681b70bd60b8c9e4854d06be0dec21987b91b3a367c27380d103ea180c2d485d3250e01cc68441f589ce23e40fa8e9288670d7c0af81b7074a2264187830b010e10cc6ca8d9d1b3e) (ReplayFast.packedGroup 6 0x4dca32dc66f049e014c32d4e818afe0d147fd4e478cde1a64a5592889b6323c43864d998072044c04f8505054a36640da80c89b5f05e40494dad806a4b4a6d2c05b031a022a6ccc2a1207d365e122866f00a652b26c7c4651b133c24046477d824e1df26c0c045085e4a5495142718eb209c264fc2250a6129363d189458cde196a32cc543006a24d2214cd811b1e362458787ff1d1a17b46cb8c59217608947238bc100ea057c6cc81251baa211449c904d25064b8c2148e710a1e181c2b48e710cb21ffc7468da51b2e31645278a4d0f1625142a38c9e9b4b02f45878da51baa202c4048e811d0e08946cc8bc09b4b36043ff8e8d1b4317b42514d999b2e31643ff8e8d10163d1c74080752176391a6cbcd9703d6363a6cbc1b10ffe3a345278a4d253201040a380df16d64d040598d509b13202c6c48e809b1f202c7404d899a7236064048e86993f39c46cc84d101964ca245ac1f91169142e2ce850b1a6e4e6a5f8c8cf10a62fc22f7c5ef1a15306601c808c95ab2b540b84b8180ea138c07c458d89023d8223bc5ed0f2605642a9858d08ed1bd62f486f526f12b5646d92e323a92ade0f9839493eb16443c093f68d7f17b40db86bf127127ce03a8fcf07ee03fa05ccdb1017236243f98dac91ff056486146c58d8a121a070c15f06da2c9205ccdad01724bec6d240b981722b540fd85e124e236b46c780e11b5e17745338d971fd6368420b8c9f0d5a1a4c8be40b98172306496f8b8111fe36c44fa8855109227ca4fad37507a236024f9d2df170236b405c8c1902be3b8c64f48ff9b5a03846d78db10bda4b7c5c080ed0fe236942fc88fe81c303846d848ff83fe18343059369080e15942b5856d1b1e01d464f8e290126055e349906281c31f9c6d640d583fe3bea05cc1e907b22b0c0f08ab71b4a4b7c5c089f313ea055c2028da106be173c64f80d501c202e456a40e193ea27cc1ec815703d2101464f8ab71b4a36842e7835f158605740d892df170232347bf88fe81ab05744f989f501aa4d0456a80e111fe32320abc1e902ad2ade0d889f313ea0f6455b532d95864c862b69300a5bf4b7c6d692fb8fe236c296fc2251b4942fe32b938c9fdb085c10983528ebf19043af4dbf8ce61adc7f6492ba5864a8494486171255079e0f38b6a8cb708c4a55869689d70f0c0af903689471bb49bc440189d633e21e7cb370fd62ca2149c2f9079e42fc1d082930801056e3c985e5264249046df87d50fae056c32d84a30f6e10bc95586fa995f07dc65752758ffe29ca926c69115fd029e05381b101d53c26784842c888f117c02f8446a16f084c10a82be9ee3164c0c148cd80ea3d1a45ec1350efe233445e4caf82d60e0496f8f770ad63dc2592c0730b1249341d6492f829e24bc18f4b218f522c82591c259049a464a590c7a524512c7e2778b1d882e109a588c6e527d5042e0c9810a95f34a6c91c4ae9995e32cc4058ca6821700ec0858fd8958f07cca274ab783e617849964a9d86fe07dc85b489396422a74592889315d22b1c97d8b1d0fce1e5c3f78ab716462c7c2ef8ed3072a42ec9f989d31fbe18342c08af915162c443bf835f09aa49d49844ab7953a2adc97d8b1d0d261a3c57c933f163d4ce616d92f4953b224c54e532f87b23e0a996c1cb02530554094531787b207a420052f583fe101a449d2f5164104ae0f7859f0256224a980c5e103d6182a095c12b03bd2a7657481e903fe2a7458e810516414bee59287f116412b762f68adca5eb1fcc59252f38a324d6a69ac5db1a6a37a21f3d2f307ce4c048b14ccf85a6220c9608fda8c370f4413e426984d209ac001800d045f184c30d822f103511e629c853b0b82170c23c47878c961e1a545ca8b175b333c03c807315f12a2e5458baca2731954218402b8d6a00aa74ec48d089a107245ac59f0c1d107e3248033083e24423c3c54325a622d43c344ff8e4e12dc27f4e298eba502c35649358ede049c49a43438ada0d0c9764391a27645b41c3839122710bde43b928d111a0bda406c80d1d3a38a440387ef1c5d44ee1c3838b22754bbe35a826ea5db005411e80670afd107e4328543083d3f5e947881a88d311a47eb4f5b9eb648e296ec48901914ac629a8712a53b451411f9126a52f31b463787e718e149765ec8bd71b3b1f9c5ea47019b3a1ff438052518fe22d228e6d1cd0fe21ff459c51cd965a1f9c59540138036004c04551b38e524b72883c72725b943fe87f8033006e441a87fd0ff006a468a8c7c7710ef20c9281fcfd900b234ac0755031833611c4049502f88d61ab2810c24124713ffe438887d1fdb08c4004826c83070d8c0c14fd78caa1aaa7e7c593252d3e262e884f31a593dfe1ec94269ec305c47ff84ba9e1f122429f8417272e417a783c0d1060a4082781c20325b13bc682a874520c5207e3e28d08827b049c2a1876f027a207c3c24ebf824e04ea75cc02500320322715c65f26e520367158eb90fee20347614eb99d761fe47644e299d3a38d43f88e289d3b1fcc404880b1d7d38ae7788e2a9b3f361c6608cfd101233ea6cacc6d18d61fbc6384d879b0e201c3fe8d049b0f340c4008d089a1f31ec3f58c7899df1fec6f14c8598d61fec6374c1d98f231b44008c7294ff36a43fe87fb1b4929ee4cb8d0319fa1fd46854997932e34043f78cfa932f1fc44038d06928f)) (q (ReplayFast.packedGroup 6 0x23b45b89329217614fc1128b7700e2353428c843e80e323b45b89329217635045b68acd00ea057c2c285df1af20f0c39089e313ce175420b84ef16e6356428786070ad22eb4429885510ae1a7c45f8849106a05c42a28459030a01c44f981370c7e0db40668455087610e44084bad83aa032c7cb4b73886e13aa5b8cb6d159a23b442582250bc222640ff8b7702724fcc306858127de35046ac84d51a9a01d421b9029082e41f25b6cd3911d92cf606884e3086e057c9a88fce9593167444c4a87844a2dda513c8ed2482253c30649dd8b2601d49b540838b0a105c26b8437010523b6476929503ee27722acc5b70d99109606884251ffa15624f7c1fb081527b60f4840893bf421c83c823f20dd23b647693d088130b8c1ec840891db4a541f188ed13bb2774969449b8f6a4bac24d49dd810a3fc2476c477129d1d7e1ea84048be34a3c10445afa8562342289c0310ebd12ce010802702ee3cba21acb2320f50df620b8422866b443c12b912c830f0954887415b82c63f3a09cd33f2556176c4a740dd8b1e036e0b18138810b061c9e880dd01b60d546b586931a7a0df468c8513066a0f6460481651ade056c3478d690b62348c1e382e313be2774345835f070211dc5138d5f164a2b2429191951ec602147bc433581ba061c0ad851306aa036c6b5868f1f0635a206ec18725a6144c0ad932f02b6144c0c392d30b620b8c20380dd06fa061c54393d10a260e0423b8a27274a10d206ec18725a64f443f880db06aa1a4c6a2868b0a260b8c19a93dd0f4612cc4f6815b0b5e037429191951aba1d9c36e84d90e321e448c245af830e4b4c9e887f101b60d543498d450d16144c171833527ba17441be8a87159e32541c08a268a27061c94a40db830e036c94a44b393de1fc44f440db830e4b4c0ad82e3080e0f641e883b705c6061c59e89ed06fa2a1c0ad835506be0e045888477144e4e940b18435218617dc25989df1ade348c6af87b303562c9429a8ac9017e3d8c7f48d4901b617542d788ed08fe4d4c6aa8513207116be0b188f7112a3af419b877f04561af43da86c91f3512ce0b1847706aa0d7c3f88d291ace34bc4548b2510aa04d456788f719064ddc75e443582c60edc6b58d79181a349c6b185f10f361ecc9ba81ab0a6a173c4c9885b0b5e239c26a847f096610d4a028d58967b061c9e849ed93da27922d8c2e30b612b16286939a950f4b7c68c4a27a74e2dca389c6530f2a18ac355418786fa061c1f182250705061e0ad837d06aa212c11285e111324da43068a87030e40bc93e87130bba024c5628a2716ea1fec5bc4ac596ee289e98d90628e273bec56285e126d2289c93e860d044a0d549cb871316d21fec5bb8b3d1a992da61aa8b751a962cf603c934c958b358c6b287fb1ac1289e6a08d430ff634fa389cfef1a9d061e2f0860d09aa22642c0856d26d2089477d835527de30049f98093144e061c5b48d171a26345498d8f0e830f0d543898d631a76301c3cc81868e27024c1aa8535158a1e643898b6d030e2cf2389c79906aa058c98d871316e2350c3f38d4496e31e641aa81878d26061a389cc03180a1a4c3894a278362289c02081ca958b2ddc6a08d4d00f23c3a543c84b06fa089444c856d02b6178430693691df60d541af888f150e34745bb8d631a4e058c5628d3927de2b349b18d7926da3032562cd630a6a35041aa8b7700f2058c2c0902f24fa2b149cb8fef1a992b1626a85071ab235e43cd8712950f212c112815b1df6223c2f0936906fa2a1c68b8ac501721fbc68f4ac586aa344c5b480791a724fbc0498f0f1a292a1e2f0860d09aa212c44c85810ada4da41128efb06aa0d7c3cc930f1a724fbc9f99363158a1a4c0c38b3d180e30140b180792561061e049835502ca061c5b88bad1aa63b5c38941879a422a1c5b7818726d5348629a80790e263c3c6a34ac596da35146908d3b158a300c0b1936d878e2c929b1d28b02aa289a987c5e10c1a135442588990b024da41128efb06aa40bc98793630bba141c9ac853526b61e649b687ef16ea355c0b180790e254db65678b7b1aba01cc0b18712a6c717849b48355261e3bec9cb935926b63fbc9afcd510fde352a9adcd450fde34fa9accd670fde35829a6c417217204540495347882e42e2839c1ff1095056e1be815b10960e0c0fc907282b74d349a381f716f64d641f18b7302b6253a9acd3d104064fa45bc534da68e17fc9d3907303ee212a9a3c37d02f20e0c1f19347129d32562798c94a68f07fc23b93d0963f175458f437d86f60df2861cc0f0fe230221bed34d10961fcc9a3837d20e64c2c2a3847710960d5485d8b7b1ace34a46a290c300f23d1c6075353890202fc6a4534da69a0df45bb534da68e0dec425835506be11dc6b18589269a30340af85471a4e0eec2208b2510aa2b34424818500f2350476c9072a69b0dec4259073269707ac0b9502381a20c148115347a6520dec4254d5b9aba1f9c6ad534580e64d0e0d59286a6534ca43f687f31aed4ca66bc87ff1af54bee40487f71af14bce6b887f31ae94b7e68e87f11a3d27b64ee87f113d94b4e9698d791ad61fd46b852d3a5a6201c9df52d39ad21fc46ba5295a0e6212a944c5d10c0549c626a8764a18742ec6a28b7b263a2b3c03a853f03d64bcc214934f1e1d3dfe23186a89ec312947f04e8d8caa) (q (ReplayFast.packedGroup 6 0x1fcc4da4173886e29244b889b109ae28020adc5930bc20f1c0f581732602183477d856d09aa2dac065815b149225c44c38a6482b710dc0ad84bb0902289a0adc37111a221243f9897902b627e252cc7f313312946376807094871fcc3ff8a84944f1fcc5274a1d8fe625e24f8ca3d02fe1fcc521497d93e225f24d0c4ad02fe202c461c7f314e112b64ea8a6c82ff0f1c20780190c5a18940108a29137629444b089a1143a285c04786ab09c61a4c03b924f217a42e44618823144e3ca42078519095a3bec1c981ef026a26041b9817e94af022c23a4a1d945228bc51389d50fce288485d8a2a934326847948a29137629444b083c701a2287452ac59506e64d12529c079217129464ea8a21145228bc3f78d39144928d603c90629467165c71e4a27944a28a43f78a2e943b08944c04a018356057c7ab49f180ea01cc4df49eda2da44ec8ac49e78ba2120427385f3035603445f88a830aaa23a24e3c481035617cc4c48955133221bc429923a8a8b135c2a2455f890206ac2f9937510a6215c43788d314c2422c51a455b82be156a25fc85b12a2215c46987050792157c25f45458bb214d420b85851e02231446d84910f8a15124d3c4d92511261e03a8426878f0f1c50e8a5d0fe6295a204c51918210f1e1e3840914b2279c529875f8bf21bfa204c9ed14ad0f1e1e38a5914ae1ff452983c714b2295c2078e2114a21e0431986250f2a17840ff80190c5a0084112898726d228cc4e386ab01221a4c03c90c4878f29743af89f114020f1c52b89e714a63b4c4c3859506d6006401281ff113215b420489a7035622243f7813514aa4a6496889f3a7fa2b723afc75f14a6279e4f38a568ebf0dec3af49ed8fce29723afc1ff0ebd279e3f88a5c93cb0f6469549dd86fe100a4a7c5c30b7a15fa388c6b30c921b4c94794988dc31b845cd470f966631dc0688e9e8c9b473459b46178e1e185c38846018c9a1804761494b877637ba326c64d1c761ff47174909a1262424378852714f124260d28ecb100e3b12483c15f13b923b63fe8a70917b1ba47c548a58bbe181a408c8f510f91e3e31f844f1b5916fe21b84171295158e2528f088a23414c82b838b20b510fe3b88fe70f29109e21b841709024b5c98a84ba87bb14d41aac4370ac64b5a149d0650f8a41a2105c20b0ce624220f8d0710492464a0f3c3410afd05a61718a9c8273105c483412b82d2079a092c16907b902161bd829280e30214476807102561fcc425878f11da0494038812b0fe6212c564935a825723b4095812500e235142ce90bb1aea202444c884a8257049403888ed2652212c09c8d7b1a8a1fec0958d74827301c4994884b024a23b43f387ef1a8635cc095c13904064cfa092c07111da07c4095842702f204949948d5b129e490428783550fce16fa1aac1f100e204946ad88ed0256109c0bc9329129e4904287843e824b109c09581f100e223b428892fb0fe64bcc6ae903b1ace07ac1aa8c0f00ea057c7a381251a52211c452904d0d3e10a43bf91048a2323b4839812a884f04ac0f8807111da109c2ef851116f620443f98a268a2301c4476859f1e06181c42592fb0fe6409c979442791da4ca421382031095109e0388b7b0fce2de2095c8ed1df607c40388591044a178430684d5102227946b38d5d0a22141c2878acf025635d403a84170baa1fec3468f05169e35ec45e842693cb23b403880850fe6212c3c780710fe6212c3f387ef13ca07c447682250bc218344088efb08922b2c9ac8d5700ea141c09589e381263c3a408c07111da2dec5b787ef0a1e2dd20f8c07111da0214112881103e22dec3f987ef10961e3c5ba481191da178426a84e306aa18320f8c8ed00e202140f883551022212c4f187e70fde27943c78aca93cb23b42f0860b0ada15ac2b2860d1df6089422480710bf2021469c85dd26b235cc63f8feb1c5249f45b449e391da07c41aa8efb086e01c42c88acf1ace34e42ee8d7502561fec34684830902105c2ea8d7b010621b409a877f0d9e4e3a408c07111da4ca497d87f325e64b44567435580e223b40ff81fd2526212a0f8c07111da11641aa81eb03fe07c222cc0750b22057c9b587a916790d56038845911a222fc927835488b310dc03888ed010a116460787f30fde212c605878f85c631fa22cc8ed0bc2182c2b6878f16d6032c25d848110220f6422c481180e223b404293ef1aa21fcc4f6884a88b34c2c425443f9aea1fec6bd41f190961fcc60741378f464e7a095d35f00e323b403881eb00e227a44f288ed010a04dc643816902564ca41ec884a826f01c44768efb1ac62ddc2c4813726524bec2ef8d7103e24fcc9b493ef159a35646a08d4d087701d41bec5d506f904de42581371ae201c46bc88ed0fd235dc21cc3950ada10261ec878e826f021403884091095033621b870501a24eb49d5407191da35e460680711ac63bec2ed9241019a35c495585250a1e14646a08acd1ab235345438b7320e5033647680711ac63bec6bc87f720e501c66bc88ed0a7e01c46b887f70fd2212c6bb85df1da62ddc4a78a2702be16249b484d51a8203346a6851b0a0e2b346ac807526d61c143a29022819b35e40388d710fd235dc476853f0fee212c769894f0bbe4da46a08b770912105c9cb80cd159a01d4049905e819b35e43fb884b010a23b41708c7e80e3) (ReplayFast.packedGroup 6 0xc44189855282b703343f88027142203343f887fd0bfa056a1bbc0cd11da17e4013899d019a1bfc46143058b3a103c00c841100424cfc28f8475040a080c04541fb92fa25620f7c4dd09ae258a0cec5f9082614e42ef8c2e8303177c251417384c2096c8364125804e04920adc6ff1509049631886330c6e18b4312861d140d033606680bd13d103360668971004e282c1e381b7024a056c06580d1158e26c20adc027141604941e880cd150207fc0db808513ee0094010815b265a03aa0adcac713620f2c86a4125819a17e40138a0b0dfe2a0453e87ed1451033606689b10bfa009c505851b0249033606683c7004e282c0128021039a03ac4b8899114da05a438181cd02b6081ca6586ff128105a60af80d109ce0ddc3ee415b92e22a04068815b1e461bfc3f58a7c82b72a043828a7307a20b8c160827313d1049637f8a7c819b25c40138a0b078e103c06689b1044a29b42738bff14ca33e447c83051ffa04944fb83cb150104965408705078629cc0b48a28819b009c50580cd14da07bc09240cd9502009c50584c90ff228a2013c6310c6618dc3168625004e05cc539861d078e009c0b98a7302b60f5c06689b115021c14318862d0e3e3b4c55b81f30b3a3fcc51e8efb14ca103c00c802122fe462420b844f1492419c2ee808c819b009c0b98a7307ae056c1e381ab0bda060453681ff14663b4c30693691322135451e815f15021ecc2af80cd149217744b84181804e05cc53986310c6618dc31686250bfe18720b9c027078e056c1eb84ad030226440b98a6d1502163c2f6840f08260f249ba928311f2269c52480bf182229044b884d5084a28f20c0c40f1da629b40fd85bf13ee0dfc5408bff033a29944b885cf0b0606022dfced314da06ac20783c502ca264c5ff8a64895b009c25689b08a37145453643d7804e0f5c5368a7d0a2b1fac54043d7844a009c4c883c7004e05cc539815b03fe0f5c28a8a3d09c217842fc83850c6218cc29c862d15021c7c3df8d6d0e0a296c0d489b102be460c066851b12e10f5e013815b146629940ff85e114fa0f1c318862514921bdc53986d1081e4da47f98a3d0b7e105c395922e82e7056c0ff85e1004e0f1c1eb8d3925564fbc0b98a3c92ab081477d41fb89ce137c4b889c91479076e3f38a4e804f056c1e386330c5a18940ed802712aa07ec4b385e1143a07fc51993ef1a7218343ca84d51d720ba47ef840706be1aac4bc83b7131225cc4c189631317057c5924973886e1a4c4c58995149628044b9498b8f02462a4c4c8931312261e0688a5492f326fc4e589c313ea275a4b3c1fb12f2222653787e714e107ee0ed815b12aa25e401383c703f6262c4cc81ff14664fbc69c87b3138e26120fdc1db02b625540d5859503f634e40ff8019004a0b8c63f840706be0edc444813513e64a620fdc1db02b625e41e38a710f664dd442981fb12ce034452a89ce83f706ac2f980bf03f62914240886f1a4a297a4bcc95503b6056c1e381050af61fc403885ed28660ba406380bd0f5a101c5278979076e279a2bdc7fd0af525564aa852712f727ac5344955804e056c31986250bc207fc51993691fe624bc4aa879512ae462a4aac15b03fe17849b4895512af255c346869313a1255e51b868f137d25560ad80271466076c0ff85e126d23fcc49781cd078e006401280212316255c6fa80eb011a436483180d112aa25a44b180790fde27624abd173070a0c3c554915d15ba0e2c460913c925f17840ff860d26d20064010877f0f460244831892f0faa129c64e852a925f24bc3fd8995147e01e44eb492f94c21e0453a402782b6009c484c3d5195d009e1c280270c660c240fb8381029e0c8c497923c8bd7034486d41db82b617ac0ed89e111db26b43f889b483b717ac0ed815b136a23b44848d3912ad242648489578fe226b2484c9570bda25ec207862d0c4a27e40ff8a3327de18344d189a9134a01d44cd86ab0d264d32476c5eb118726d43f389b28bd712b40ed45418a821f9c476457b8fe22a12256c15b087307a499743d782b607a40d885fd070a14e42f0840883b7056c1c2853903b617e42f081ff07ae06c4204c4391ad90f5e4d787ef1369076e0ed89ad100e26ba0edc409095a056c1eb81e9036217f431680211fee08f40ed85eb0bda4a2c55483170c4a18b4353840f003200843ea8c9d011615ec29788c30c4a18b435386310df60a3449389968bd7056c1eb8385004e18cc18481e9036217f431885390c4a35b42f586f71212078420382db052e276c798490987b2056a0edc15b07ae17f42568ff703d224240ed84049213056c0f483d903c1230e31886330c6e18b4312861d12121fc453444ad82b607a42b683d9158510264f2815a82ff17849b4415b930e10240ad817f095a289ca4288c2944f230c50eced913f116662cc924293f3103c00c84110042167428f8a5693e3202453a44ad8812202c0bf4409895a05fc0ad8409217636144b883c714e613a4167859d260226c41dd81ab01a23bca204c17f02b6178420492ab14e5056e0ad898782fe261c53987f314f1261e0bf898713431fdc5404987901205fa204c803101229f20adc17f134227c469c85e10bf20e1429c815b08124fbc0e18d6c82b7056c1128a591321056e1e3815b02e60dc44fc84d7130d27e64b28b3d1349261e50e84371402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b7c7dd8fb300163e1402e82e11f42094c321821d10c6227401c8111038e3cac4cd8449011a05e4116499b85c23e841298643043a2194254800b1f0a084c29d85391dca1b2c7e18fc70d064ed21e3cfbb05c23e8429b83c7089e162e40a8fb287cb04847a242e180163e142e285c30b8215bc2b8829f053a0a6c7e184d31e1a3ebc0f283a707ca0b844cd899d0b1630c24cec7e31f0d266e1f282e105b617140058f85053615c414e81e51f5e3c342b785c1053e134c4cd83c91e75266e0058f850a7617142e1829b074e14f47d58faf070e3e9418482370ae20a740f2856f0b820a7c2698fc313361f8c62f499b87ca0b842b8800b1f0a0a742e2829b03ca3c3414f8fc3096e3edc2c58bfd04b609647dd8edf08de3c2a2c5c00b1f0a0a7c7e1829b0fc63eba1f2cfab00163e1414d8faf07ca17142e183a70ae20a740f28f0d0ade170414f84d31f86162c4cd87e31885266e2d283c91e8a12dc0688fb702422bca2c5cdbd1842162c06882e515b5266601c856f0aca0244045811508e51a6e224844f08a23ecc9228fb6878f00bc129821b10ca20ac0058f851dca0de47e182b71e190de602780ef00f908b63d483f706f1002e29b899b00160f1c1508999045a0cb47d2853b065214f41848fab070a218c358869a908304447a243c7933208b41968fa50a760ca429e83091f560e1443186b1078e1a6e9638fa0878f09044cc83c71f6600dc7868f5b1f860a8c005422d93322174961800b04822104116867300a63f0c15c8f0c878f219c47988651056090429b80450d363edc4ce8fbb290e44e476f8449005e01441e382f48d37011429b8f61094a3eec7e5842d0cde3f1c22487a70d35267629b88151f7e011433787390d321a5c22487a7272a3f1a4ccc9990a6e266a005c5370016266e32786491f6620547df400b801621ac42f8999a04200cc17acf2b0467071c7a2400b9f5e0cbc120853700164ad442e82f51a6208cc7dd8611204200dc0178fb3132f521c76f42f5848214dc0008051204249fc76f864f1f76521c7d9400b9f5e0cbc12088411f5e0cbc1208619132e3e9417a800b0459265e7d7832f0482085c116805300a23c3476f8995807214e429e809f24dd26262958af71f6d159e2b2856689ff03c424684fe930b19cc7ed8983a6761c324bfc4291c25258e27c84fd1c85255629b8f9e8c0318044aa87f112c525f62c2928092f331b44028c7892e7259c76488031d99259e3f687f71d8d25964aa8e391f2a38da4b1c7e71c59256e4ad84f509e22bea4adcaf509fa39024acc5b50995255e20b8eb492ab18043fc87f30fda3b02214c4291d1525063f98e54925f1ffc73348d7966a1fb459b48398fe610a21cec209040a4862136c6b7137220e4136439b873a0e6a27fc7dd089a22cc46b84fe924b1e7498148ed91da47dc39b91f891db1c9439591f48f0f01d485c457d806a1e1a1a1c57d06850dde01b8376918707fc7ef46598c961962041c5d501050c162c983049173174464a43d387a6517a444c5971a691f763238e9c8ebf047453146ff8c924c1a365c64b1b5917f62ef93f28bd7366c01345dd851e2df2056c0ad0d95176e6eb80268b7f3054013414da16e05322bdc5d527b5157e2ef94328a4f176c80e44e1878635f226cc1591ecd13261ea94be89070fbc16944258c8600cc204d45b04350f1e0be807e86ef193c45c8208840b192491c41ef8492091c4ef41cd839a07bc645826104be41fa0f7c1cd20f246bc13191b8839b07340f78249049642720f7c1cd210e09448ed41cd848e093c126908c82b7427c39290a0824b136458a40cd8c925262042d18d010a1ca43979186810b453c391914c804f08140668027024a15ea013c027024a22240664027844a049431980cd004e07fc2fc815b039a18b4042879f096616740f78d39017a02fc64e8ff313b6255c8c341ef82b6073406680270c6618b40928625146607fc2f080850f3e17e4259859d24ee0f1c00c8025004202341bb848903de0324306852b0d5608f44bc82e91fbe0c5c49343778042056c0e6802501d6033401386330c5a04943128a330f2a07fc2f080850f3e17e4259859d0b0249dc09a83c706ee4fbc7f9942f125e17aa1bbc965130a28c4182c4e3281d081609280cd0992049452180cc824b009c0928da100e1067600c802525b9049609280cd12f61024092c75f004f056c0668027078e04944fd8205140a20243ff8a07141a42ec69c819c840b009c09289fb10160332092c0cd004e049450287f1142104960928d39024a0c140ad80cd004e0f1c0cec22513fa256c271845912fd04960ad81cd019a009c1e380250042281c1bb8135084a27f47f9859109c21a34092820501d6256c068940f033a4362102c9fd0b2210dc503820512aa1774501848313fd10960138a07019a2b2429344098a4e03321bbc027140e03342938027140e056c06683c7081e0e4c50185e1044a22640ff897f0b3a18344fe8ff309aa1a348be8459082e256c05f89fe833b080c4bf415b819a009c0ce815b13f61fcc508415b86ee009c0ad819d140a07ac2f081b10bfa14e4204419d82b60ddc2fe80cd033a1bfc444419d86ee4c840ce41bd8ff628920cec377037a0674066842503d64214264ca2b095b1f9c5174425819a0ddc0de819d1485056e0ad837687af249418e854e8797) (ReplayFast.packedGroup 6 0x219c479885d258614dc7d08f6b1e1a0864218844908ca04c43a38fb68433189c4ca416180de3eec337824502c23dac7864161802e00fc1684141802e00fc0058fa700ba08b404541318c8609143378698824300cc0378fbb0c86206c43284a910c620fc00b85430d961124090406f846601bc7954121812605e40a0406f8242005c0058fa700de3edc237822d012501be090806f002e14dca438fb300e208642e0853b0ade13540b08fa105220b6478684cd01e6224c2a18fc7043e1e547e186ed0e6a04c216cc01700720484168c00b1f4e08b47ec416180e2005c29b94871f6600dc327881b10ce4b1443284a9026a04840058fa702c201642e285b300721d7c0e5416189aa3ecc2e0856f0b6613341468fbf095e123420e910708923f0c3a989888243210400b406f802e21040374081823a3d1203fc449012501be00b8537290e3ecc32886531f7e3f1c0058fa71e8a06540e380931e56112420f40178b8215bc2d985651dbe020403f8fb702c23c3407882d1002e194432a8fbf095e3ecc23a848d089a2bd200bc0811dbe01bc1218f850cfa084c16880171f4204843ac875308f101be168807f1f6e3b7c0b08f0d01e2013c2b785c1099a01bc017821b156a2ae443284df20090b46038801705ba3e820b0cedf002e3e8414e8f85048600bc0b0407f802e3e8476f802f00fe0a747c2824302c101fe00b8fa100163e9c1688edf1e1a013c04080171f421d74037802f00e20b640908f450436219441582e11f6601fc22480c70a6101fe01785c50b8215bc2b8807f06ee05e424482070a5a079415184d285c31d742e0856f08c619547bf852f0cee134a16cc01707ca3e82090cedf002e25947d040819dbe3eec34d8fbb1dbe00bc12e821b10ce23cc321808102423f0a040cfbb010203b476f802f04ba086c432882b002e3e84037800b1f4e17142b882d91e1a013c03f8f4502f20ffc10382a303c90b6600b8fa11f763b7c017825d02c3086c42e92c31345020676f802f04ba086c432882b002e3e84040869b1dbd0486334872b0d31020603e804f00a23c3414e8f84802f3b7c01782550436217c44081211f6e03d400b8fc30e6a0b5200bcedf02423edc07a802f04aa086c42f888110ce23cc43288d910563b3c29980171f761d1c22880810d3a202c16c40179dbe04847db80f5005e095410d8865105614dc33b8161134a084c00b8f8500a201f4224844d22723eca0b0cedf02423edc01782550436219425480710a6e15bc2b28fbf0fba3ecc32a80450862031c78841219dbe00bc12a821b10be220409084490d363eec0b0875105c23c3407782d509823eec33b900685c33b7c090869b1f7605843a8844900de131c280852e82c33b7c090869b1f7611240178255043621749618fc326320fa47c280ef0cfa3c3417085030e523efa090cedf04aa00bc10d886510560de4786806f020e04847dd866d02c2140c3a894408a073b7c2818fc282c31c84a20899a82430954017821b10ca20ac1bc8f0d10ce23cc42e92c30c863cb47e182b7015e3e12037cedf024201bc7dd869b02c119ae15b8f2d1f85058676f812100de3eec3218fa1005e095410d886711e62194415837902c23c32280c10f1e8905863a286990cde19a43358f8480df3e840b0806f0d523f0c40b85210a3e00bc12a821b10ba4b0c3548fc326323e1433e886510560de478680630426058429c853d013e00a40208500902f3e8401782550436217496193191f0a19f4038821905c20a42354c255005e086c432882b06f23c340b086770ea20adc7c2805100fa03b47a281c70a031404795466d891212941bb8fb28a0300bc12a821b10ca12a428084631f661b2c1798fc68a030954017821b10ca20ac1bc8f0d0a02334c260c73f1f7d01be7d0816108921304027805100de3c347c283e90cd70adc7e144c188923e840b0802f04aa086c43392c510ba4b0c26080ed01de3c342808fbf0e7e140c7e184c7056e3e143a88989091252341184503805e095410d885f11022174961931909063e141598fae8a0300bc12a821b10be22043ab84a71f5614ac1fa84c7133913067d0816107d23f0c33b8751200e01c410c829087d300bc12a821b10be220442e92c326323e1433e82e11f7e1ca416a42e18ca21d5c35441618b661594303408181ea095401786430e8e11441bc86990d3a140403e80810a0619a4336866b0b2a12040b0881711a21302090cedf00163e9c17081210b6615941ff860a85c300bc1f48fbb04ba086c43392c505c23efc32485b30aca181c3aa8fc3205a3eaa1f4c5b30aca1d7430341219dbe04841f449a3854a0a747e189b91f090fa603885c30b6625941468fab1f7e1f643e48d05198e1c941f48fc305463eba4b2c0710b8a17042b7857104863e1414e829f05363c347e184d31f5e07943f1870f0e4a0a347df41218b661594090469b8a6e1a6a300c75f1e890f1e30089648243182c090860685c316cc2b293bc85a30ffc7a2422d832a3d12005c00b1f0a3eac1708fa107e2094c11683c710be22044d182d0934b14ec29c86512765268e7d0889d1e1a3eac1f882b7133b0b4c4cdc7331f85227607680ef01e63b7c7db803900ba02da1e3c2e11f42094c10d821d078e19247df422d85c20864116858b852201c2116c22d1e890f1e29b80370b1508b629b8815078e)) (q (ReplayFast.packedGroup 6 0x15c41a143af805e0eba3eec0310fb9269e0228f608c97112478744bf8f6612fa09ec64b02791ef63218d968937126c3ea46bf8f7a1afa4d2c4d713e903861dd80e0920f138c48345038d1e140a4d1c4b713092676469895293372f6c3fb8be293333a6c3fb8ea2932f2cbc3fb8b36932b254c9828b8093131fb45f049538902254a111ce6304463a223cfc41108261e7a4bed3230abd212e139884a92a7135c4a9400789f6001a4b3d2e320552596039836d03091bbe3778070884f161426b8426923317cc9cc48dd87ee47fa2d3c50f0b4d163621b84d70b19236616393e6913b10dc26b92e3257d226e20b8c4890974b547cc40d9886e135c06c4805900a2ca2421c2cf08f6340a420d0fb22de150c8bc483fa2de43ec36591788d9b16d43664817a3fa2e320ddd28f0dfd03960dd80e5005106060c0807081ff01d427180fe902b138c70a4789a5d203e2338c671102a1fcc3c48eac902b3aa43fc8eb68fb71fcc5e844db89b650fa1abc79d06ad1f1e814936124751e9e42b883501f107ce0f983d901d23bda37ac6f500e11e7e26980268f131e7c3fc87888f3f388c3f88e268f13389c4058eb68e1f39ec3878e730fe239da3a9c5e103d61832387c70f1cf239ec3f38e768e1f1c3c73b445989c61162387c70f1c1207fc3a98bb90f12313c3cf8e750cda224c85d8e3f0bbe4fcc3068e6909aa11623cfce7b0fde39da3c4ce771cf61e243f98e088f131e2473a81f3265d1e263f78e7a8ea73b4c704870f9cee1fcc73d45038a0634221cdc0ad07351b6e1a2869a8d93085410b83d107411af60ff93ee8d732aac354c6a91a1a1fe467f46a98fda201468045ef8bde202c3f98d008b7316e41d4469b8ee21e7a336c0bd00e118fe31f87a305a119ae3dc83a882ef04bc0bb46138cfa4af2308c6110c261c32300c3fb0581132e20884130996009a2f2c0a311821b243ec45c58baa25f22d9c2150af9160e2f287b50f121f5a2bec71b004e23722bdc5c70bc64c8a2a6c4ed082e125229cd3ff18f514dea0486aa8a6712042bd452f84e601c2296c6570d4d142603a8bee8a0734143468cd68a032aec3f78ac087230c7c77f81cb003a142216ec9ed07220b741c4913489bf3db45b044cd8702024a260c4c104b2097c8cd44c1a3b609548cf44afa58a210a0d3c4cb099a1c0c06581a70fc911ee16582c9165d0d963938735229d0d861f2836506da0d845c1447583624d049b786b888571e4499186bc883b164c45f884926ce11521f4c3e901e603d482043e9a0aa03c486643e587ca2d541b28b6287cb0f9464c836b19890f961b1836519410ebe321825d247104fe30f813e86eb03bc01593ed05a90ca676d8bc90b0616245ea42f78a9a2f5217ad1750f8a45e2170d0b10f8a42b216ec39122ad08ce119907a85b3097488c42d180a62512119c233238509be1f791fe846709748c9422f99ce009a116c6491fae1b5210cc1950125080671a8e330fce38c20fac7f312cd07b63e286d283cb3dcc12b90108347092ca594161a5363daa0a0c53b0a724f02090c5370ade15949ae842b007e11ea08ec6b71daa1cbc334887d11ea1c2a05dc877111a1df2040c22f05ee09ba00bc2611f01002e1198141023a3eac00b8fa10b8616cc09080811f4e0fc442587d9002e3e840058f69042214e429e8cc704c2091c12f8fbb1f0a3b7c02e899501763c3444e8af081033cac0058f6906163e9418c8fc700e2002c0408f688243002c2ee8f68823b002c7b485dd1e56002c7b4812106263f1c1f1811d1f4e05840f281f51f66150c00b8fa10422170c2e0853b0a7214dc2b785710b6615943ed8bcf00e2068c78e81ed0402089c4ca8c67112633dc78680d1059a3a4475888dd09a507d60058f6906263f1c7d580171f4214ec29b853d0096205424484a51f7e3edc32287410db6245c48c889b0d620ebc1c2830906520dd4130825f132e3eea0f2cfc71f4e005c7d0800b1ed208442e185370b6605f476f8f45132a044478681e51f664aa440a948708ca1f6c7dd8fb70f4e03cc59a41e59e8a05f476f811102f23f1c0058f690086005c7d085c30a6e16cc2a181e50fb6022c67b805d048e3e120f2c0171f42002c7b4821102fa3b7c4ca8f0d1e8a044429b8543112603cc7db8179051e129c198934f1f7611243d3857c82c33f1c3e38faa82833eac0058f690bba1f247df412180163da42e185b30bba1f64795811d0a7614dc0fa411d80163da418583191f4a3f1c7d5800b1ed217747df87cd00e2020629b86591f66031c025406f82123f6200bc07100160a247b4400b85ea3d140408f0d006601bc7dd800b002e3e14122866f00a6515410d4017802e04740378fbb00e217042b7829f1f86134c16f8f0d0b8a15c414d8faf03ca1cac3f1870e8017002c7d38017032a0204786803300de3eec7d082570072044410d885d258652cc2ba8f84810302047a2800b1f4e005c0ca805900de2662040c00b1f4e005c0408fc700b200cc29b803f272a1124300806f1f76190c7d082570436219c10c88f30cd63e1208fc03f26b90206090803300de3eec321881b10ca12a400b808102823ecc365844b1f6e047c7a24141802e01c429c853d04323e14109805d017502060908081002d0486019806f1f76190c40d885d258604847d9814102c23e1210cc06f1f7619bc1228017007e) (q (ReplayFast.packedGroup 6 0x45d2427c6690f520fdc427890f05a529060618649054e2874104820500662844506805d1b1d287642f8697110219a4241920c941b412c0e3905a9057269c4158a0d143a43c490c8a279fb64a6c1044a1d8ce6269c324869704120814508d0ff038e45ba506d07b237e11bc104885f11020b4c1fb91b7224e27ee0ca8d329057269c4ff90a70412217c4408483054e42921d8ca0b0b1620ac50191c5055a483c3f18483110621fc94692c111e224c41d889fa9057162c02480c314161acc32482a9055a12a420a882b0ce61a5c1028001149e24c2254c649095123b6a2c820890cb19cc34b482ba37e41ec23287dd9e124d92388c0590e13327c04644a9895219cc34b8209040a482c0008483257224c234bc6b310ba219c42f88f1258a220451344a9a37e29048de442f818e01c2024c071018e01221f6c2a923890de632491b28093012403840cd889210ba024c3790b161a5c50583ed095248ac91091ab019a03d402444a9941629742548a0d0e12487c91284510c860ebca2c8f2c8e131924066886711e60aa48e191c108a20a2a1f6c3790d2e282c3b0858b07da02f455d80ef0e1248ac87991ab019a0ab442f92111102120a384ca0b263212a443592c310be21fc1568483241a0ebc8d04697a33247a48f591e711da192438880cd0f8a219c8f688f3051611242278e2b23c50fb61bc876107da12a491390f323560ebc02780ef005e21948bb882b023201f4224844f0186071c298921b1bd24e5a254ca0b095246a487892250cba34441d744a994161acc25491a721ba18f4334865d110621fc44081c111e2241434b870b0fce1e0a254ca0b0c920334433885f11e6220432e90ef14220a2c224844f1c5643aa1f6c58b14b2282c1bc84a907da48943218669075e219c4798f2d00461124227922d1c564862254ca0d0b150fb62c580cd10be22042418a0314390de61bc83ed00a21d9452f91e5233247a48f58727005e033435986490e2219cc42e886510ce1f1447884a910564b148f687dd220e194c8f180451d1a4a8c224924100fa13cc26e87090fce3aea52fc051141629749159221235603d401780cd10ca12a441587dd00fa486c2248e8c94bb4c6443592c310be21fc16a80f5234a033490f43ed86f2162c1f6919923d246c401791e5019a2194254882b0fba478c74684490552438c02780f100f90fb60388a0b06f21d941f68a5b017a2aea52dc0f501de43b21f6c58b07da296615491c687db0de43b2858b141602f41549193238a470401786490e2203d497287ff165d0de61f68378930719cc4c189b894af07240e185cc814f14a407580a70bc207ac0e543ed80a2269c1f6919923d600bc1ce885d258624c21f6ca570e7e295c1f68a5921e646ac32e802f1a220e7252cd31910d64b0c42f887f019a197486e4a57a45646a498c802f25360e721f6c3ed234646ac32386b30ce64c64527c86b10e24b0c48288f510fe289e369870b0fda0b4a1f6c58b005e0e7442e885f2586220498c8483055a48421bcc07106f2289c1f6867d149e46648f491eb0e4a1c443e282f323d9293e505867d017a2aec07790dd05e62842513c58b0552289c8d8873f23890fb68d891c5238e1ca41f64a4b838e431a522c17d1d7d2836154919294171cfc399922a940b4c8c46f43798e42289c1bc83eda362464c8e290df141603321bcc721134e162c33e82a707da46648d491a3235643748d0865d0d66191c01883ef11064b2441487c506f246b422486db8ca61aaa1f6c02f14860fb41ce886710be4b14440865d23c61b6c327865303d91b6e33e8fd323d23f448f583430e221f148f686ab0db6502a1f6ca43140a283420191d923d647843f183ed1991290e87590e321d229061048d11090528fe5608aaf0fda2afa0f6d1e923d647b435981ec942343c45088a318f8a43d2513c58b055246c48c991c5019a217c4408483143b0ab48de4a11a1e61c448784a05805e486490091e321d619241fb8a04941b0824505c85f11021972502c0ef25c9280e154858a85db044c1768d9907f20b120a6c651042a0174a5f82a9007223040df814c940319842be410d80b2043227bc46f09ed27fe02e80b689ef1d4427b49fd8c8619bc098890b121a4b0c42f823113f7000491c49f99daa000c91c49f790ce23cc14549f59b4a023c22f846d1d0102de01c8115016d0dde246837689e313c44b1c4f312c527ce2f689390bc904960928b0893db19bc34c88f31ffd27a608393490a61279610880630c26276e221802893534c6499d89a88cbb03bc16a428b8e463c9a142c65d05160a12495c2450b3724ac42e8208821b043404744f78cee4caa278c4f709e2166a27bcb0909ee2bd233ac6b30e19015e33a80570461274603989d093b300e47ec44ed89da2c1a284c509168601dc59d450980e614224ebcb5f13a301d4668489b98aa226c63249cf98b231a420b8c4c877b0ef454c494b93a2273c4a58e349393272470983bb1ba9274661e8c77077a30aa4e7c3c3079237024e5c3c9078637124e4c3c3079236ea4e3c1ab201d136e38284da93871a4483149bf82120b0a251c4a300e126d635b80510ce608c499d870a8b5f45942d791d493671ab48f3499d933a215a4d8c07500ee2d9a2b1c0450ac526a6339870c827b00d409e436187c60d8227fc03109fd15c639692488687) (ReplayFast.packedGroup 6 0x47b2056d1e923d61c943248fd11fa6070c0e381c9220602b40f694c9122d02b633e83430552194c355846b08ba502c6448345015a49aa10ecb2716621ff4749419180ba00e405182150116023c2d081b5004e00a493081430a7a059c09982fb1ff504a603880c700e2282c0008129032246a410e919328f6091c8d3919d2902468c14590dd05e21d941bb91a4851700e4081805914b108760388129032246ac7b98f750072282c000858b00ba07c43b091a704c2467410291a50552437425b80f3043a044488c4191941600042c5825704a608fc0c8828b21be470c8db91c5290246fc178876523820dde079848d017a2c22178c115016e11bc02f8093044a064c0ca85291f22134a145c58b0002282c0c8825304ae00e402e81f10ec2489c87781e520264814102921d096e03cc05e821d811e119c58a420580ba00e408a89f483e301742c589ff297e1d941538039017a022c11289dd1019064611f82530072040c02c808b055246dc0ca929c8253000409491ab04aa42ba094c001023204c433e858b0552282c0948765032246a48d2907121ba13fc8d186550d4d06461548255208a42a407984b7054e42943f183ef0c2e20ac16b4131826241c413191a68263095c12a90aa8253000408c8a0b0b1604a40c88131235241c486e86b304c603bc8d389a70cfa0a9c8d191a10c8e0fbc16b8881120a1b4c3e282f3235904c6000811905e2282c2c5825704aa42b485582a7214a1f8c4d390a7006e19240988070832304a400081191416162c3b089a70cfa06448d4907123464374359864701de0a9c8d087e307de0b5c44089050da61f043e291ad0ca61aac291851f0c9906463b089a7000204641788a0b0b16095485690a7006e0a9c0388649214a1f8c098c27704e6206c3598eef10ba219c47892c50c2e1b4c25887c10f8a02b4858905b1fba295a094c001140604660f88255047e41ea024c0390b163f14011c111228900060008049211201c408c876523ca031c8f491eb0e4a466401191e72902478c2468cde804747a48f587250c9219a41bc91e302522434011828b23da11247154129a3d247ac392864910be241410281ed006624dc881411980920004844803923d247ac39286b323320454094811921c604c43b091e7032201748d8898513fa12c4105c4490a5506463248d8f0e12478c22489f7041104c64d389ff23c6289c8d841298c92122425286d50be2478a08cc0490002422402c8115007247a48f58725233219243598d8f23c6082443392c511e607b436987c102321c44224846f0516479a08cc0010092422401c811500b2162c6c791e3081a46648f4864923d61acc3b082a908de194c8d8936504163c943b58794800310bc08c8765141601242c58071000246a483880bd007246ac35991a50e16437407984b713462c2458a9193091a119c02e8d892345000608c8765141608740948001244243cc241811122ed000608c821d00e202f40948a0b06ee000490f91c521e219cc079819080031acc3248783026252045278697040a000401984a905aa220c43f92c111e224c438684b721bd04c635981310a6246fc4d190ea8f0719248e090ed0ce6014c34b8209040a485401994810f050dde09487651416162c1bb921f21e2120e0798aba86ef0ddca4082150146132c01c84830c920a9c50e820500662aec254c0f31496434a241c64900ba48743348697040a00cc884814301150dde01c805d1576023c045846702560a9c6748bf701a2290a094c0390eca282c2c58103025248ac91082a9238e0ddc90d9481244e20b408180390fb90dde24683771612112427c9365044a39f2094c0390b16132c08187651416280c2549481025248948e289fd08921f72094c6490d66520452780590206028c10a8697040a00040198783055a04a407584b10e1a248c47892c110fe24c424191bc825303a40948af72202442c416c44913f91e0e90e91c12212251449b87a3244512a625492190412217c44084830dfb0ab490744a9855a12a2298c6490412123443291c0843b04645058049215242b4857821d208a03cc25b82d5110621fc946882d040a000400180d2843b012450590ad215e0874501907a86f3112c1bb421d8c9219cc34b821c823310bc08c413186f2244c48b92c3251a082410291bf000224c208cca0b0092162c08c922b235642bc01c8115026243cc3c18761244e1bf48e381a310d6217c29846fd80ba363c90d820910be220437e82a724211e0e4d3846f2436082442f888105a60fdc8bb89fb241104c60248119215e04542c580392356282c15491c70f061c44224846f08ca489c90d88ed02611e0e0248119215e01641d8c0b70ec1046602483b10232045482d43b180e2282c02480c3076246a483886b3110e437452091a70c7a213c8ce8a5d23263f6c66782d110d61ffc482878294bb017452cc08b032a4462520c9ff08de464c4c284b10a5222261128092910f0ec48d486b31416162c385c2a9232619cc15691a10fc6120c385882b91ea221a1d8ca0b0092162c1d8882b0ec2290444490f1238a48947ed863f0f7a21ac8ba922d0892217c0e38e2b142343fc1ce4889949e192434b8531841208140198a0d142211949cb85311112071c77d4a4f8cd219cc8e14a418b1620ac0618a41215a489402e8643109e481c045890f832a)))) (q (q (ReplayFast.packedGroup 6 0x1f1449a4083808641ac04182be814f0c643ea40839416020c053876106321f5468282f51b0e33ec0ff8128868b04143f88c76834b2c9c59787f11665045e08b81a5295e3b2a103c0f522e1029e0418043013e0324835865706320c5c00284d91b02029c103822d8faa0bd44208cf6840f0fec15e41fb869208b468440a78faa282c05381779a0a04a666187ff1a05029e3ea813d0eca029c094413da0960b8485890a70a8633da053c6a90a1e147c11280a7151601840fd88410c0a14da099c1d9040d04a665d813d198d020e02180cb20d6282c041876119be2aec0948cc30816100c0f481ff03ee0edc0bb412994160fdc84a9209240e46dc8e792050c7a01444da87f31289020e02180cb20d6282c09480830816100c0f481ff03ee0edc1a2813319be2aec0bbcbf719f62d8437388511f1104ce021809f0192001420183b7081607240e381c303ee07fc0f48657019641ac108876509aa269c09987d511be1ed43c987b70b860ddc1ba817686ef14340138a7686eb1aac2d18a8b0a1250240ae81d5250623e467c89d686930d244e880750fd633621a4cb5f0fd62d9a099c1f703fe07a432b8211026602520bbca971572041455e4095800a05dc350850d08d611e4075809507aa10fca348779064505de35593330b4614a43898a8b0cf6131419181770b9a07ee80d900b0a863cca0bbc5c3129e0d240308176826708441e5832b0a9e07ec294856d02663e4a1a2d083215e41ec179c2d3110621fc960828ba54236fa116c22d00ea399c3f88e5a845b2d2c0828bd683e3514c5ea4083808641ac094868b141608444dd8cc319761d944d3813d198e1f5446f87b50f261dfc3db892d14ee32fc2878cb9010632f209eccc50ffa3304287851f1c4232f465c89a5197d04a650583f7212a482490391b7239e26d4359867326323ffc3f689a925864b14369887f0dae191c16a84dd24023f8490140ada5764c62023c1290002010c8358a0b015a011c18c87d5027a1d8411681f1046e0a2c178d42f165d0a2e30081b8846f411413190ee845b0b2459887ff08f507c65768e3305c2098c07790ee827b00040218129008e0c643ea80ad20d619f432b83171b02136418580cf027a1a9c35587650a3e0b041fd81b9239a0bd459a41b981de416a09ec7d5027a0b241f788931e260cf41c1822503722cd44058b2a83731ffc402413d8faa0b0419e838302f208940dc80ef141a429c17090b1027a42420dccaf115de1ff457540cfa1e243ac86390f521ca1f1432c4047808641ac0568a0b04de06e41f1822d254221fc16b81f1019e41147f08046845b08b412f9209239e127c87340cf84de19f450581f1210642b48578a0d208a08b4853820d0d6a026443b887d081a191c01a888d258a23d436982e106264244093800f019e24f430c870c837319f432b86a7015a08443cf867d0cae28143b286570cfa06e20f8c25f097106e6355851f078d064611b89da815b010c8358a0b0196027c056831905661f540c8876103e206e420381e903fe07dc18583a1022e0694a0e91cd17ba295463a41f185920fbc0f88b308373282c021809f03221d8418c87d50566018c1088a251c6600a40f88147061606e41d0894a8323018c724837b032102b650580ad032209be13790ab04be4812137c26304c242520c8c67d13ca064451282c912d1064601384130cae2b1435541298002010c8358a0b02521d8455d8191058209bc18c87d51a0a0bd41fd8cc30ffe210a137c02300921ea4681419183220c6415987d51a0a07c41f78cc3080e07fc53d41f1a4261f149074191815a330c1f783f7056647fa094c04314164a9c059812909961d944f28abb14b64114023c0f3008d04a69538043000a195c83582110cfa11e450589a702520c5c18c830b0faa06443098e49058200840f8828b04de1a9a145c1b724d109be1f183830d5604ac1128c8915d209bc55e897919c234242ae8cea84df1ffc4058cfe83e30b4c441887f11664a8411681f107f61aac224883e83e32abc66380ef146243c20c8c67d06860d148004129a54e02cc021906b1416064402482b304de04a20c8d2a70086195c83582110cfa11e435383f70cfa064420581c703e108b684190ad005641120f8c0050cfa1aac2358c9727924bb4455869b06450646355851f125904a615989e5080626ea056c2b30805012684a90e7240e0dd48e74023a3a242ac912837521dd00062c58001025246640568049004606448d8947b0482479c8ec903103e2424c8f2876523d247ac39280c713e606d487189c1096e10cc74a41b58072028c28282ad036a40fa0f8c46f012606548a24023815a04a40114191815a01240948fd30322162a024c0ad0252008c094828b23ca02b48f491eb0e4a1acc8cc8001009246c4a3d91e72902478c01b848d0459012605680390b16028c14584cb025201247e88fd32332000410a805d03e2022c047802924c2479c2d081431e3e059c12d8ffb06764762145c0ad02524664000828b236251ec12091e723b202dc02c82f0851704a405680491fa23f4c8cc800103e208148f3825b23b102b62178129211201c405e81290b1646640008243236209748f3825923b247a48f58725054e0aa48f087e3051602b48a2428ba1c61d948f280f1166502b60e391030cfa47a44d391e3015a1ab41798449083e) (ReplayFast.packedGroup 6 0x143436282ab040e08d40fd81c7080e3d541cd4235823200e477e41fb86f60c9417f83590b9a3dcc7998f8f202219bc212414181561da42c586c7006212bc1e789e9012604c41ce858b0d8e12bc29483d3038e05049cb81fa8283130c2fd81b712aa0e7c19240ab8b161b1c01884af079e07140558141046a07242d841418cee194c35582150d8e05043a880a3056209f42d981610556030c3b890311b4a1184103857e846b194c33b86c7042a06dc023863924ce1dd411a83a48157162c01880ab09b30724254c2af080d02ae3a8858b0d8e00c425783cf038a028c10a80ab056209f40b082ab055e1c6c21c80c3290240c46d28407004e1b1492181f7038613fc2308a770a76081c2e687770afd081e95b80d681571d4433b858b0d8e00c425783cf038a08540db820709b21a8c0238a7724ce14ec043830101560c9409a81c7095245c226cc3d31d1a136427f42078ea207dc1039277026a064c50644ff879e024c0b082b7023207ec103905a83f7024c1e781c703f604f226cc1590aa512be051942d017a186a0e2c2af0805058652d90a901e64112018c3c7044a00c41c185e125560c849cb8d39012617e42c580a30d8e0714389831b0ed204c487f850f147e1b1415582b106b63f740b08a57073b06e4869435ba46201c20e2c4430bc24aac1909397044a34e404980a3042a07143a8850f0cca009c155835b064a05540e381750052182c2b482b100d50d6e17e85b2838b4bc40e389b7023228fc09e82b114b500c61e385e125560c841128d390126162c051870300621da4098850f0d8a0aac0e2877f055e087465d8cbf197233148b28cbc86433bec0e38526838b17841938321038e07140a382af0c1615ac2b6856706b60d620b0cf7320223e3c78a839d0cde0582231d19321ba469c31f91ac86b30e7c3bd830880bf40447c78f150c7e406a023c6330af900c63a8924125e2071c9c1400180be0d6401880470002118c45d91e923d61c940bb89b286b3017c018804700020d64231c7d50cc2010c063822886b30d648f443d784ca093c84491b1065b00f42ba405f8062011c8f491eb0e4a000402f91e707ae08940bb80a723b231fc3d484631a0505de112927b23da05dc0ff947682ef05dc19684638f5238c41b68bda87af47a48f58725101a0d6449c80a702510d668f58725022d0cb618c91d8825347644f7840b08061ea459781f703d20edc7418ebb1bd613cc5ed8c730ba24cc4696405f8062011c8f48fd11fa6000432b8129044a17843568ff90d4e2b242ce867d0c0e42fc8d886232112084402192a700be02cc8ec8175049a0f920f6c2830bc904a602380310002195c353867d0cf23fe48f48043254e02cc0948035862e00d418c8d8123c504a68d891e923d61c9410891d9022e1f5418991d7065a02e404ac17506b1017e4d3805e806300043b0847b09b200043b2804723d200c428f81ff255e017c205403180021d843b2804723d200c427f92af00bf478c01ac3170252440a018c001008e47ac3b2876109b2195c8f487251fa647644f780310f821f5418e83130086269c88191d720d6017c8f18035239642243238a45095e492a018c0470ec21d9400091eb09b2476420589ef03ee07a4291846f2112118c8f1803123d2191c23584030cae1c941088043254e070c0e481c720d60f5c05980952206472c871849f10ee21f441e92c5148a07b418991d68a471d8432b87650d5634cc33e908923620f3c12681fa89b31d84000847b00021d9402384d9062e440c05383c71a72147c11292af0126478c1c9831921122a2c2a191ec89ff0c5c881846323c604a6323803506320c2c8f6812923ad13663b086570eca47a48ec84d91a72147c11286ab012619f484491b1049a47ac8d8867300a24abc8f186470e4a010c83591cb136a08c4435890524961fb43f38e0115de01d45d344d98ec2195c3b291e923d61acc3928211078e1f042f687d9254e269c3da87b7017a0a0c8f183770a52472c32386ab0962492c3338db1122513164ea8a7114421fcc5364047885e011a25cc0eb00c24b3a241c661045111ee06392a684071fc463e4201834a0d147418e9b18e6279c6f541f5840207d44b987ff1d95065e57687f3165d062602d8da501160624205405f88de0434266808f0126102c02f805b032e080c29484d30b8214da23cca05078d117655e8ac10fe22ae221fd0a705c2494a21dc383067e14da219c3f7155d0f3e8e683cf166907c60f88be086eb162421d421d87de2372023c001008e0dd410e811502221d840218a0b017a4bc411486610faa045a10ec375008e0004021906b0ec2282c10e8add0faa0c7494c8433083e0894406421d808641ac10e8117081b08945648092843b107c112821c86eb011c0008331017a011c0008331000a0a0c0218a0b01061d941ba8add0faa17b446f831d0d5a170c0e58471217e062402d808a86eb10341ba443383ee107e97c808a881b1ab4564811686eb1ab42388a09043b367c10e82c91ef5020e97c80b6808f19b4023800101060dd41e5c3792156092c83d437984c609248e143758002011c041804314160d240258fe108ee1d94920811680c301840754349869241ec8538247212a0c6418b830b05c242c4825865921210d26124825f238a46fc8db80310c8e0c6418b830b239244048da81298a86)) (q (ReplayFast.packedGroup 6 0x178433b86570d4a05fc80681c324d902ae8f4858b0156035c8f340ab8e6e02ac0fa40d78d8e178406b40af806a089405787690a32147c292801323ce47a400081ed255e478c094813d23da0c648ec87a907ae33d4670841719a904f63d187c5027a255c74441eda3d218f42c5919905560ac419093972362438c8f1947b0cde014c01b8af90461050642f9238827b1e8c3e28e6282534abc71040af806a0004009875123ca34e42f0822525e24aac0ff805f0282024c2c59089056205a202fc05f11ae1ffc3f98b38806b004c000803523d2203405781ed0faa24e43308043027a029c11491e7018e1cdc09441ed815e47a408b8737027a479a057d1e90b16466415591b1015e045c2c582ab2362466453d8245044e479a057c7370e7a479c8f28a7b0c4602861219088801f049c00740358cda025400087190e2a1c6c013801303da080405791e9006a479c38d8721014102be3c887d4814318f41e780af21c6083c18c91ed0f461f1405080d11d41083e8ec84030f520ad432d91b0815f010c15b82b9013e46c4201903f063242248f682510f46207a01ac001002607b4100871b004e1c648f480950cae15f450287150e363f447e992a708f600d405986c52792102c52b81c7015d080638d80270e2a1c8404a858b23320abc15582b1095e101c8d890e303ee071c029820123ce1da4122866f0f7a08c4224886b0a5234cc4588489094a422428991e2840346647e88fd30ea24794100908901e2090c22e42018072024c23884610312080453b403588f6195c01a4201a31e15fa0f6c09500021c640f68b11078d07b6262847882d303c487140a1814207a48a240a18f461f1463c4095842208542c540138002004c3ea820f0cc208440b485ed0fb21eb449c8add014e04f418e804301424a6411480c7017a025463f8403251607dc0d283b7045a281438e82011d2a31ac6f18bd31d76261c67d4095841e1f543308043045202cc05e8add063a4a640b4813d01420c4c2f6893903da029c108880d046a08940f58a0512961a0c33f8237057602541f0423785723f641a991ff04de0f92067ce0d15da370461e80cf1c3108d65398a790fe62892116ca73068a29a2107c5ed0fb21b0c2c582ab055e0ac40b487d5041e101c0ff8a7b038a089e33b946a841f203410780a1038a330c10ecd030fe6341a107c6770e3e495492341698bda1f643da87d5037205a20e2c1c5047e092c8d341c5a326095c8e141b9842228020b4c71b004e1c642f687d90d861f542c582150f21033e0d59002802710bc00940af9fba48fa009c013000202bc108813d014207d408b889903fe2b242f085690ada165c205840725e24e5c18c82b505720c5c18580cf039606cc0b485eb022a2f9a0b4c11703ea07fc20681b905e104f632b92cc815f162c36382ab055e02bc2f080d701424bd40fa40d78cee1ab4806871e815f045c39f8a7b235208fc8e240a18e7e1d14912404ba6822daa018cf392011004e2178012804707240508a56802719b40e280310e42000438d84390e3202bc170876900461034a4b84470a5211b400980010816101c18c82b50b32012418b822c809345cc125912680272b642248023007a06241f1800103ee07240e181c70026022c19580c90d8a007402e82bb07aa0f441fd80d71e420124330804a80930c8c024830881af2b6406b821d044e012e3ca80498a7649aa011c0270422000402180230bc222640ff85690ada102c107840680472b640008703079e01241ce831907c6071c7e0804b004608dc18582348047008c09e80ef21e2438487a863d0d6a1f149644049881609bc02481f700461ea467e8bf916c605a467542e1815e000401881c50e3608443a88657028215f4564853b079e058401e948108e206241988461000a15fc3bb87790ee20b840fb80130d8a295a170c40b062e499406740af800200c40e283e30e420adc15c8403080e07fc0fb81c700860f3c7ec83191f82012c170876913d211241e5813d05a6220c96088b3069202bc90b92290d96442a1a4d1c3239244043c791be85c31c843a881410692112409e82d301ea220c90a9109244609f645986ca841f0ad40359261041d0876169888310fe070496092a1043a09f434e81a316421e8c8dd427da44a00ac8e8421da1de438487890df0d6a18f44f641fb8fd63a2a0e2c0310e4200041e38d390bc20894955809302821da42878027038a0f1c1128093255e0844021832115b207ec1c18319062e0c2c067821d046a28fc1bc843e846b03bc50690a721220b8432c90b0843b009c0c88207816601c20e2c211056e0ae4021809f019207141c18175044e0c2c1ae879d0af90716137821d038907ee137804900460fdc3d48cc4838b331c66287e71991050633b86570d55017e5798af10fce2bba018c0010b1600c402f80ab83fe12a202fc58b006202ac3b4805f02821b1c25780a30e423f7415582af0e36081c20386c50a52295c22481e51ee63e3c4fe9010828314bc2c5405f8b1600c426c80ab0ed2162c01886c7095e07141f180a30e420504158827d05560abc38d80c3040e101c362852903ee070c0e3805f023207946d2932508da17344a787770f7d017e231805f05a617344418621251a36045084141806205040fb85b0828306dc01880ab0ed2162c36384af038a028c39081410892) (q (ReplayFast.packedGroup 6 0x168464492611902033c2398121023e160c0a8888b263e1f4401182390061033e2f682130ade15cc343932326a902ae05083c7000200d405585dd0eb60284009829f015219b43758087014e011c0bb84ef09ba13cc0678c891d32385c3f98e96819f396472e87f31bf902ae40680a1802600d414f879f053602a433682e305b602ac0608013041e16ec2d08001050a084c53d80a10956129c239856f0ae61a1c00a83450de215e43ba849a814302841bf8128815700d417180a90002177453d80cf07fe0b62050c13f137a08f201ac035078e02a400085dd0026084c01a80a7026219b402e93370072053408c880d27fa1b9437680a1004a028c3dc87b5264604ac2be8239015500d6054866d0026000408b816100ba177401c93371ede06240a585a10ece129c01a82c107aa29440a98119029a3fea0b0c0a90002177409881530002294408bc0a90cda004c0008a7b022e01742ee8039266e04647b781890b4205341a293cb1ff505360f28fd082970ad44ee88208233404c7e982571ee9045e2ee81308153000408b82e50002045c3a5879f0eae1d64009866d01520f3c0b0814d09920b02054c001022e1d2c3ac80130cda1bac3768119099202a41604119822e00043a58651002619f433687590f3e1b74109931f0a761aac64493230dda1bac3ab816108ba17744de851d1c92008c61d411780024c340094113824a2c9a088ce050fe23802055c3e10581028637581c4806b0a1c05440138002004c10f803514f602842ee8118814329ec406821f0bba045a01ac00100e20a3c00080710dda004c3a5874f0155004e11b8035014204640098a7a814308dc00980a1006a045c53d40a180262032023c23512fe1fcc3fc8e7e802700042ee80350002011c00984a70ecd006e00d93de80270b8c00080470dd6004a023c0a1006a011c055c11902a5011e00080ab01420a0401a80468027004c35c4047878e054c17580a9008d028600080a101564ea446040a1806a028408c80a68143000401a80ab05c61bb40538047022602a201ac0010bba00d2043c23306de1fcc4058b2c806b000405580a1022207b401a86510d82028c143814b06f21bec0da82c2806b02ac08881ed00020a0436082710ca21be446084a10bd2411c3dc81b714f600d417680870b990de6360861b137e101a0f6c0010eb2044405080ab1182052c01c85b1058607dc0374111800220343ac80a1014e0444000880d078e1bb437580ab0153028c64740a1815207b40508a7a83db02a41bc81ed14f502a6000875901420de405586c102a61bb40a580a902a600043ac888f08050de6000880d0eb20284053436f966e1fe4594435da8722f5211bc5dd000107162f69354815700042ee80aa834b06941b740ab838a02ac0008a5102a5071653d80ab846e02840888237014204640e292f9016e02aa176cf8f1ee609047fa42c5a87633920d2c1a50fea271211bc00106ba071414681ed05da366416283fd046d0dbea1b8b2886bb0d74050836f0223044494e911886df07141ae80a1023200043ab80ab80720afc15e83d925f2027c2828fd901d61184a0285b50b9207dc055840a86bb00040e28759022d07161ae880c823307148d8947b23cd0286050811923610d7600082e594a20f1a09ec8110e19004e00087590026011c1728039027a1d7c00d8349a7fa0f1a169c2d3110621fc94692a113f10d1602e818d06fe066c7fd433f8cfa51aa198c1951a3504c60989199211209748f341699a1e31b20b0c16102d24222191c46f007a3dba16cd05b05b245ca178c8110ae10b8603a905a82d305a48f242b9873a4512157c0ef2925016e02d8b7e85134aec0d1426fa0623694a04415382a63eb43fe87e71a01028608c80a1233109467418e7d0fe23a1a11bd119224e09048b142359c26382c3f88e0e84672bbc57987f115d5045e00983ff02790306060811684632f6c5ee87fd17a5030611880c11d861fa476042318fde201c3fd8ec4845b0a2403842278e561cdc915420f822600e47b741ed83da0ffc893905b0486446201ac3ff1551000601a800105b601c2100c4fb12b507b60f68435236d07b60f68243164646720f6d07104824252055c19303950006000880c8027004c05592050482469a0bbd21d234a0974854413da232449c1229172815702ac0094129880a033c0fb85ba8003000406bc2df00e1033e06791a720e209948ce40cf819e096412d90aa819f481412e90948157093c122919c814f17bc49640478466011c122825120e1011e8d390ab0486470a009d1c32326096c8db40018002004c01a80ab008e1f5405380c7018a27cc241858a814f035c8f385df0faa2b7409480a703fa0c740e540a781ae479c8f4863d0e6e177c3ec87b915ba3f447e98703014e1124564817f0b3a40340f588a524da252c26a86830cfe1a048f091b1129e0f8415782b902ba0cfc8e590e3019e47645a8836f1c8d029e06b91e7025247a439b8225014e024c8ec908907ae137a094d1e90e6e162c8cc82b1055607b487191b108921ef206bc5df1fa63f4456e92630faa19dc38f900d248d011e0558035002600042ef87d9012a011c3b48519012a177c3ec804723ce42ec3da87d5037207b2023c7b5279a011c1b440af8386498c01140ab806a02bc00980011fa247a47e980ab01ae479c39b817681af) (ReplayFast.packedGroup 6 0xd7c0e78d2f10a621540ac88c7109208c45948ebb1f9e3964948832b1cfe105427a86d1092908c6697858f0ba6361c1188e92839f073c6f242f785ee2f820dac0bd023203541e5811901aa0f1464283c5036a058c05983f90ff62c9c67d8fa31bc50fe60b18b2b1f72379a1e2c1b5018e361c3fe880708022cc20dac381036a51345eb41b58ffa50f208cc0bd023211ec1c080b306be0f140da8d0918f237c459a8eb508e62f821e2c0b306be2b5c6d38b831b46360c6508c1b13160edc99c41b5823211ec1c080b306be50340ab81b501660d7c25081ff0bc21834305902f0b0210340bf80b306be0f141fc82db094f3d9477843f9815250841fc4447888e224a1fcc9c31b950f165cb83c507f112865978d0317b637ac2398eae888f2c2c57f8391268d10166e5864b1ba50fe65b18a91059a133405486ad07f22eca0abcb2917aa3aa467e8de508e631b208cc0bd08f60e0408c8405017207fc2f0860b0c1a05fc20687fb205e140c6c98ca3146a2e1208cc47b070204640ab8c6f154a2fec63a8b4b03fe1784305860d081a01cc166868f205e1a220abc7fb1542318c6358bf7168e01cc3c081ff0bc218340bf84d50d5e311c17180c718a504661c0847b023202cc1af8157088e07fc6f38b2b1d5611cc67f444786be02cc1c0811902ae1284063844689432cc47588ded08e63412223c38108f604642238cff157e1784305860d02fe103481785032182335a223c38108f60464059835f0d1e12842238eaa89431784305860d02fe103481793971fc6494c5298b00888f111c2398b2a82af0e0423d811901660d7c3fd815703fe378c5938cfb08e63a9a0abc7fb070211ec063815719f633cc66f817f081a124626f864b19a5055e3fd838108f604642488ea711261784305860d02fe1034039902f02ae3942248c7fb070211ec08c80b306be1e0424885e10c1a05fc20684d5093601cc834905b1f7a0c3224dcb0915fa1a4c03c82e28923111c2398b26890701dc171447b8bfe0302118c5ff10aa4a0c42488f901b6180c27e823088f334bc5fc8b4901b62a8a239c3c51315118ea0b8de4888f37946778de687f31a4485a83f9211910fe3cb87aa886b4dd40af8fb087a736745ec43a7a83a37920b0c16107a6413c131911c815b1ccc05640b3816606dc1d3435d858a0d721e8d0f7049643f2139ca8f0fde2a52059c3d104e60e84a3180b303fe06dc48f442797f21f9c5fe421f843e2a82186c7c920c90aee5b18b650fce2d9a148c5011579087e55387ef154502ce1bd83d104e6518c1d08f350f760c3405980c324ee07dc16d86c902a60c2c17f821f05760a42202c3cb1b4d087e139821f0521100645c8e8487ff057c1fe42bb9e2e08ec01088bd0181087e1398f990576087c037892687fb17442798c8c87af316445c8aa687ab0ba406043bd877a369a1e9c16104ae095483143cb81d229fa0fdc1fb1d110ef66d587e71b510ee634990b2874f1ee49f8439d873a14e21cfc3d11f690e763f887f518e5080e68787fd04050bae200925f0b89073e0e787fd05d5073e0e78df081d302e440080e886df17fca0e836f1be10cfe19f87fd07370cfc3f58db487233cf4926437f8e4647ca1bec0b90fea2eba1a2c3450fea273219fc33f1b6d0d5e17e835686f32cdc6858db511723a2a06ecb9701ba2b7a1b7c7eb1be503766c180dd19650b8e2ea8b1c8253135c171412182520482056c24901590a261258288807f00fc6c7423789ae08da095c36b025505de1b68176840303b410041ef858e07ba081c10313b10d0e2bb8342869349dc1c842d184960b420f7c22b03dd03a64038db281bf03a401380de868b37bc3f88dea834f11fc0d3433f8fe236ca198c7ff1be50bb6130824722590bae4038dec85cb1e9425a42e3882e161421b85ae846f105c2ea823685bf21642e242d980ee109a14dc89d11890a3e240843709ae23944628490850b16141be4281a5c62fa208bc1171bb909c64cd8ba6846f10dc4a44235890215120f6c80903d908ce2b08fce841f20cc03a902482cb17dc0b287991c9634ba0f6c7fb0fde38ea08cc1ed02322f843f48be283db04645ed41e583ca2f8c3ff8be483cb1fcc4c441d79c0a1fbc700401f8e42007c94287e91c71007e00f8e3a827f0ee409f41c58fe6397a0dacc7b0fd231ca08cc1190ff61f9c5ef411997ca1fbc5ee401f9c6e1fbc719401b8bae0462008c01100423062008cc190036004400f8059009506265d2836b017105de0bc892906ce362a0b0d055229a0974889413f827e1b646c6414b829638ea0a8c12115e505360d584bf03ad04860908a9a8297272c620413f89c22fcc6094131a5ce0612095c799266904a61e183bc82430f2456d411fa0aa4524227914c823317643874117967a373a067c92907c902ae5778e0109de383a054c0a900e601dc5d940a995fe01e4548403193623362009c4490d5500060098031053a02ac0098031000202a401c809f02060d2440640a9856602a42018109066102ae06780ab078d033e00980310566100c1bd8031002600042ee80ab00c6392409881528157000452880c1002600042ee8a7b067e04c2054c2b3080d02860599261038e518201ac1b7074d00c605083c7002600d414f821301561e7c02e800101420a6c054866d101a1d6c16f86e50dd61b742dd820f0072))))) (q (q (q (ReplayFast.packedGroup 6 0x4c5a059c3d503ee02ca10fc5f7138e0eb210ac06f073d07ce1b9836715ad04c67ef80c0817b0b6c059c06f081502a6127912080df02f4054806f25160c6c3ea828d07b2517a054c06f0bda02a4a1987b5070207cc0598131153e0dec5a28c6d0b2a26b44d58bf518e21bb43ea877f06be305c58881631dc6240c411868b128610fa098c37b070202a40f980b300de17b4a1986ed0faa031c3da87b70b862b747e482e906be056423b8b1115520c6419483fb282608542be87650ec213541bb86db0cfa168c161940901960574928821f0a1204c407c421f8fe22a8a0f9c06f0dda2b743ea85ed03fe2aa2059c37b0165073e2e885cf0e1d02ce03785ed015250cc37687d5018e1dfc3da87b70b8e170c56e8fc905d20e04059835f08ee2c4455483190652504c10a85b30eca1d8426a868b06ee1b6c29485a30a6e19ec269815d0196073c6bf81d510aa23dc42481f3030a27445948ebd15a507ce5ec843f17a9073e08281b506f2073c0f981ab07924d0c4c98a8a83e7374c65988b91b05073e56f889315a2267a0dacbbd179a0bac5d94159983e2d341eb8bfc822f2f64680898b1d5903561ce8d9481530e0403780c7015203540ff8efb072a4bfc2ce902f081a3fac357821f0a1242e44e7889b0fde506c629841718c503560548d95073a02a6063838100de02cc08b80d503fe3bec1ca92ff0b3a40bc206815901520b6c0e781b5094e2d8a0e7ccf30922337a0dacef10fde00c2054c06f1fd606d405481cf1d063abc3258e5e839f0b6c77841b5836a073c21a80731cc23a1c3258eb2839f2eec5e58bb100ee1a4c9a341b58d1e1fbc7f188fb0cc62eda0acc159196e32c43f78cb282b306d40e783b90fde05620dacb951bbe37446e480730c950566370906281ab29ec1c08117016603540da806f06be05647618bd50792057c9ba8073131621547548849030a16042a841598702045c05980d5036a06ac0ac835c836b031c1af8a7b02d305a40da87f517b60ffc74141b597c60ffc7454169900e0b141ff8250822f0e0403781a503fe3bec1ca92ff018e224c2ce902f09aa10347f58291022e0a440da8a8f1612126c57e87a302d106d6148839104e61fbc5878b0302d301e49a34117965e02a422340d5868a118c6f1406f80de10e406a406f817a045c03780b306be342455f8cb517f60e041bd8b6524b2328c2ca8d2f10aa4a0c42488f91f9e335c5648cff1276031c671411780de035417480b306be0e040a981ff0bc24fcc99f86bd1df6101c1db842702d206ac3d8801b036a057c08b83ad10aa21247e78ccb0ab6333208bcab3156a045c55841b596b22d6c5ab823516b905a65a98aad195a2cf4654406f817a01ba074c15f09ba329481b88450aae0612037c35f00de03a40fb81ff02d231e459a8be11d82057c28b83fd1d1105a607481ff00de02cc08c820318dd04660ff81f7020a379c5958bd7086a3b12074c06f01660d7c0748ecd18f237c459a83c907022f84039815f26ea262c42a8eb510923bec0c2858f1d8103a603780d501d22a941018c6f267e278435e840d1df6312c2848c570c96319a074c06f01aa0ba4059835f01d2101c1db8119035607441c0870124ba17849f9933f0d7a3bec5e28bb5177e2f3c06882d8823350742f093f3267e27846ed8dcd167a2e62074c5f700de035459c8797079e17849f9933f13c21af4305840d1df62c645808a93161a1604929939700f2057c77a835480df02cc074811903ee07fc1e781f302d207dc0ff81f1079e0fec3d880d505d20d7c0af81b514da3b0c53583c926ea0dec4c5885510b6369c7548849112a25443cd83370bce036c7e787e50456160472c8703057a23fc23e82c304ee0c643c6806f14ee249a0dac1f707c605241bd81b483e71ff43f383d318e206ac0acc37b1afe074208cc0e901aa0ba41c0837b018e101c1db811902b2306c5a48aa3040631ec62a8c6d281a01cc2fa879b0bc24fcc99f860b1df63174624858118ca226c1ee415981aa03a41c082e9018e101c1db835f06f6046405987b1035607cc0da81590bc24fcc99f8efb0036088c118898b0ab63a3a118cbc3176608d45e64223977a262c3874159a4ba29b40008e7f1b4e29ac3e581570ab6179c0ac8e9703963d6438d85c901ce3ea20dac701073622e40fd41198ffa1f9c08c8c5918e217849f9933f0c1a3bec62f8c4d09aa06d463441198fce1ff40d5811903a20f4c5e085e127e64cfc77d8bc7176e08d45e841d182be3b8c1d181d083e70f3c58585e127e64cfc77d8b17022e2bfa08cc3cf161e17849f9933f1df62c6c5818117846a224a074c0d501660d7c1c080e903fe0e9c08c822281d30dbc07481171bca2b7c99f81f2822f03a408b8a99185201cc99f86bd1df6308c6128c270d261e0458f41178fce03a41d38ae10bc24fcc99f811681d32e5c5c985e127e64cfc35e8efb171e2e2c40b80e884472e5c0828b3e83e71af477d840d00e610146f041cf9bc202a420241b5886e1a4c22941198ffa30b456f815f0a2e0ff46e940e9971a10dc34984531721035606a80c7018202f40f4875302fe07cc29540d586f602f40da8119039e03a406a8da6839f046406a81b5183a02cc1c081b505ee503408c835f039e3b046f88b35115234bc09a88552506212447c8fcf1f12088a0e7c0b3070206d417b940d0232) (ReplayFast.packedGroup 6 0x9748cb423386760ce415e40c7818e0b02118c6770cfa0af2117c2630981031e19e82be817b0c0c01440b3818e02cc39d80bc84532f7c0028ba50fe62f6a010c22500422032038d43100e1028605080708447212c038416d82da01c20a4c14900e108562af807084073c6403842019e3601c20c7c18f00e107ee92d807083ef1b8c03841f3850601c20f8c28d00e107a614380708187030c03841db84fe01c20eac27500e1074636f8070839f1bcc03841bf8dd201c2058c0b100e1065e00281970cda2cca0cbc66d032d06f63cb817b89ae105c2ea8535050a124c46288c9255a21a40bd8170820b248408292f0804324240fb8020836b0f04a2841a587b63f520cec67d0a590646961828a800f001ca0140a1800e02820bac0070321012e003804a82db001c4be40e5800e03920b4c0070af50596003847482c7001c215415d800e24920acc007263d055e003879082a7001c9a04149800e240a0a1c00714ed04fe00381748273001c1b44131800e06fa095c0072645049600381428233001c9304117800e499a089c0070c7100a60038028820f231c2a641058ada041c5b540dd820a037408984dd09ce39f2089c113020b2c4c08284e509d22c1a082cb13160a13f473540dd9d2a04942798e6c800b001403840c981a21e9c1a540bf82be1b9c08b885507ee4c42013cf3500e100962f081eb289500861c080050bda4a7c7bb814f0b9600e41a482290bba3242003c021004a001c53e4025804a1504003c477000d00863e080210a82009651980068043001c31886330c6e18b4312802114e628cc30e40218042146a003c0250192001c4019274800f0324012800713e229f2012c025004e0e6401280270826104406e80bf000e28ac00280250c62189437c85db1d71032601280218042009a05fc0bf004a046400386310c4a032408280050df2176a08cc0c90d7a04160ed8a48817f00940138413082202fc06ec50f270903262568a28817f02fc0de8a28817f00942f5800503390096003802510321ff428a4025800e150453640198bbe4032003c007004e0064010c50f01b9006626280070b7e006401280050cda0322003c105000e29cc523897b045e281c01380bf12d229cc28388bb044a04643a98a37131a289446689ae800f18b431b86330c4a18c430e80270bbe403400c80210732089404681190256141c0988a3d12e2001c4c841318fde2024517412b9492202450d4119804e0e6400c8025000a07fc97885070191041601380190c6218cc31b80250c5a189424481050c3a177c80686a5073208940958119000a0322095c8091341046600c8021011a103c5148a1f142e26044b0868d082e1e1a082c105004e29a453085df201a28dc20b86250c5a1a945398587004e103c00c8021073208944b4808d131a13bc03a90b90f461ea483b88e111c649cc41182330271041631886330c6e18b431285ff0c3a27ac53940dd8e36132a06dc3e1027e451a06ad2830dcd02ce16380b30179031e06391ef23ea1c9c8fb40c7818e1ce439691f8818f0dfc8f840bd99561cd43a0923681671cbc3a3923480df450c1319058806300c45604005800a0b9c03789ee80af036c2788afb09da2c9a002c0b300de02f47ef81e900de325c02b80bd13a61e4c06387c107c600143908001076a229c456880f039e01bc7ef81f706520ba40b2878b0efe3e341db8b110dda08542be87610eca13540b48603036a23e447e9283109203741d68479183502f6111806f192e02f40fb805708ee001410a83e302620d7406a81a514f60d9c0a48156800b01bc0a988c300ae054c0b689d30f161e4c3bf806f1f1a0edc7ef8b110dda0ba439080050f820f8c00085ed02ca07dc0f483b52866227c35880c711e2221464b857d0ec21d94345946909aa05a429485a3096212cc08c812b0cce19ec0ae84d3019604140ac8b5f19a23374678845d13a20b8a0acd3fb0652058c0e881d5188a314428482e318c104163f8810502b1058e0b181f305ae477c33a91dc83a3215442b88f7106a4c4c3d5416d8b6a171ca1941698afa1bb4350850d06ee009c3db82770d9a04620a9c0b302a6088c06a41538166085403781a5017a07dc082835d192e35fc0a98a7a82cb071c5074163951a1fc454a415383a206aca0c4149829205a2098c37d1b4d04ae2e185bd28124c8a08cd32302d9036e4b180da822f406437340db8402395c2778e7c80af01bc64b80b300ad030606884da816707fc05e405780ae185408c80b3022e2ca46d38ec117aa3b0c636940d0bea1ebc10a8de5035634bc00080c10f96214c42a8849018e39fc2ad8e9702a60d9c06d8fcf0aaa39647ce88e8822f046405983cf0256045c0f8411980ae185408c412b80de04c208cc0b300de04641e780c124ba0ef41748403076e058c42a812b252d058e0b188491dc6054a095c3ad042a0e9a08cc06f018208c47ef4057816601bc19483cf01823f7c0f4805703e2045c1de8c6d042a379469788551092036c0a9411783d20f8c19f8203029207ec7c488f925060854697836e80af01bc0608f8d076e3f7c0f483cf000202cc19483e3046249741de94430a6a4a5c08b83b511464b0410a83a7023234bc0b2805710aa2254095411780de03047c683b71fbe07a411883bd24ba0dac94b87e7042a045c1d34231820a080a111c06f05b6)) (q (ReplayFast.packedGroup 6 0x177c0b485e3123a1f6423f877f0d9e12642e241df92de25dc00287f312bd06f61038028835f0ceca5e417384ca05ca06ec4d501ba119c02b417590da1e840ba41538c52054a0acc7d702b21f520a9c62f02a502f629780bc82f7164c0bd41ad800a08020c2c037246501a61098068820b07f40824183842e1dd408941758be60a3a057c1c9015d05c612589ec829b0f240a640a181860282072c21302e902fe26e8417050a03bc14d8492815717d421785e11a724aac3f981710786060c0af818501562bfc5858593017e2c5c0728441264e2b7c2d485ab127211dc3678893046e105c3f0828e81cb1fcc0b883c30306061405580bf1a7217849558aff085e2c2c58b84370b26057c2fa885710b6234c8ea87e111ce14d423b889281ab267437340bf9a7225b42178b0b0bc24aac57f850f2076181c4498569090a2c440b481630fae1c5c3bf82750b8a032c06a88da815705c40c1815f07861fcc2f092ab015606b428780e50c0e1b9c2c08855109202fa0d6c7f30bc24aac055842f1c8a05c40c1815f0786393426e8ca509d621142ab80bf92ca3352055c17103060f0c3f9842f0b2601d405581ad1cde034427180be835b10bc3f980ab0306164c0b8815f0786039437388551092259467040ab830601d42c9818502e20f0c3f984ef16e602fc06580ab02be11dc74781ad108a211c941869f088217149c58dd8835b164c4b28cea830b05c40c183c30fe61fb42f092ab1a7210bc59a8e631d12164c03a84ef16e602fc0728ea082b31ed40ac4183844a07943f98d39044a2a442f092ab176610bc5de898f02e208542518a510b8e1edc5cb87d50f8e2f0c28785e302ad05c63f98d39003608945a4818308ee05c43f98d39003631920c1c7f30fda34e400d8c7882e31fcc3f68d39003631e43f98d3900362a8c52887d50efe1784955842f0a7e3fac0b885930fe634e400d822500ea315427784170b8a23844719273104611542b0818507e6024c85341718fe617849558d39003631220a9c15902561f6209bc5e10c0e1594306842f0bf21ee435f802281cb032c05540d98b6e16e2055c50f0e3609d200dc0050082009409a81eb0bc23bec305860d25b215b426a8b6b0196006c055889301b21f6c03a83710f1103660f58efb0156006c457800512820102055c8af01560014020801b01b21fcc58140d9885e1ffc41c87f30bc207ac96c88af176e22bc2f081eb27e6393c2ea860b0ada2dac0658581004a04d41b88e6714a21f543bf854910c2236c2b089668157006c0f585e10c1615b40128b6b019622bc96c801127e600140208135015603640b888db25c6254c3f980e3178d036621788388157006c2178005008220e40f585e10c1615b45b580cb004a04d40b888db25c6254c00d81eb0bc24fcc00280410fe62c6a00dc42f004a07ac2f0860b0ada2dac06588af25b2004430684d50b024fcc77d8005008204d4055801b026e03945858a91162e25ac4b7841702f603642998ad5273e1db449940e581ca2ef403a82e101f20fcc9744137885e22bc2f081eb000a01049f9801b1df64b64305856d16d6032c0558535004a183426a8581026a1c847228aff147228ec7268e630baa12045288181042a39943ea81371b95006e0f58efb0bc24b64305856d16d6032c05580110c1a13542c08025026a006c0a98e451766393424081ad108e060c9a58d90835b231c34f84970a921b3c3bf87cd05e9054e0a98b0b0b1a2c5a0a9c0e50fda10a2072c17111b64b8c4a98bc301c701d432540ab91262f34729870f132a3a3a020c1eb115e06f40208e0101c602ac71b40e3885e383c64385fd1df62e9c70d83751c4502ae0558efb1c4502ae2f081eb085e010470785d9115e38040558025026a05c420b88e11196124c9f98e1a8083038c3f3842f1c26009402080e303d606b41038a2d1c3e054c025814701c906b60d688af134a38120d6c1eb0fce06ba071c1eb01c60b143cb81ad037a22bc0d881eb085e0e5464385fd1df615b42c082c317461c3c70a8dfb16d6077c03a84370902032c1db84bb14a2085446888d511a61eb445f8837129a115c07d87e50d162362162c1eb035f3bec71341ad9df63892071c1bd115e038c7028e3b03d610bc64385fd1756387c1ba8e1281c7161c29a81bd004a04d445781eb0bc210bc39080e31bee380c50a8a130baa0e542fe860d0ada37e426a8b6b0902032c5288181042a1f546dc81378f5a1dfc2a4939f2802236c20d841925c62464815943f035a06bc21e8707103a246c36940e3837a009409a81eb0bc210bc9f980e31c0e21cc65e40e383d61784305856d16d6027c30684d5004a04d421781371432038c0aa41378b0e105c09b80d8837b07ac457842f15ca2bbc5718591058a2bc464385fd1df62a245738af3037a224a162caef0fce2bca0bbc7e71c01033e067836107ca05dc5d342c3902a37ea0d2c6350f2a0c9205ec3db1fda069405e83a0852334245b28bfb08b233b2146c38307b62402145c3e92296435c077906084ff143c38d827f04e90a1e82180f3210d05560aa814700510a0e221838284ff1c6c14b852f0a1e23043b24277a0a2415411f904e84eb134426785691a6d01a604f8063005101460288069263109ce09883a884bb130c362409188920242128c89315c6105c572423584a64232117c4c1045e) (q (ReplayFast.packedGroup 6 0x3dbc16085a102d611841a8857e80a300bc01f80512159003e007887680a3014411691e880a3010c1318249244a47140318e49088601a201fc02f02c600f47ec8037844a0002017d1a9006e00bc01f8051215a016480a9017016e4894122825b00ae4712028c255048601b201fc163006e00bc028858b22ea014c8568059055a483c06e91c50ce647a48d4842f007e4864327820910ba219c96188f300f6481c0ca8109089211bc796922480a7037402991c481bb00dc0288a0280a701448f4802f2352014c98c4051a3520144856802f006e0a748e289b900a721ac42f805280a300dc028920701ba035c14e82a1238a483c19780b91fda0d4c17d812881bb00dc02c802f01ba02dc91240dd8e06089a028c02f006e46a4085910d00660144390829d052e47148e981910c46217493f922480a346a401b810b221a00cc0178051089211bc91286430cd21022028c163035100be01b802f215a0144487810280a300dc8d4920700a2094c120806da3d20a748e24051a40e46a4036910d006603740288037055247148d4885d258622dc37e40dda35201b4886803301ba217402840dda5424b0c01b91d30b160a746df91c480db00dc01790ad029e040a028c21b235100be02891e9006e46a414e91c5005e0a5c8e9402f848600bc0c8885d0435014690f91a90e06058c16380f50e6a095402887631575014601b82c70b160fb48d48255243e03d401780510892113490c8655008a054c2184037a35243c403691e9006e42b412a80dd243e12dc39a865d110621fc94688f10c22526206ed0f100da00dc85691a923d20954029885f11021ccc32e4053875e082491289a7243100de03691e92352014c01b804d00ba471411f893110d6217c1049219134e3b74912403780a600dc03687030761015e102920680a701b43818765006f00e403691e921e21c0c0b18037243e03cc25b8735162a119c26889c100ae111445a808c806f01b48f490f12352058c01b91c500a608fc498886b10be082490c84650ac6024a01bc03900da47a48d4816313fe3dbc912844908ca190c12b8f2d2432243401b814080db43c48d48163202a405c03690ad0072076c8e9849f10ee4a3496080dd243e03c40f791c513fe3dbc102922508ca481c321921904b600dc91c41ef9fb607b61228623244903c60b180010a3e222206ec0d700da42b439890f1096e076c8e9849f10fa23d435b870302c61c3433991c5085e16ec11280dc80db01b487881b7235242b40f680f1243e076c8e9849f10ee4a341d79225134e061490c41ed82c6035c10f81971012265a0dbc00103fe45d20d4c21922e905fe0e3910c82cb194c0c14163a2ea07f40004153a482000203cc09300f242b2084c059021230620a8c01103e9053612a81ef2321030611780c0825300e404f812882670bc424f411ba06a00aa087c49d04b9041e28f86aa81d3194c09c40e3a3d24894397922a81834274770906e80e713dc33b81530e3d008e0878132803f07c449c40118e4220340398011044a09c2008c0730022007c2178e0e803f00443fb842f08510046390880d00e6122400887f712e6007c4cb82cf018239942ce930118f6038c75b80231be6038468540238bbe4da48068939209a008c1b68d0a804707dc2fc87b9036e008c0f881e91f9a0c3c33540e380e61c844068f3712e503060398721101a25cc3fb80c11e6e3ada060c0730e42203400f899700ea112416784f512e6122429f84171fd603048f183f3083a083a060c7f702f2007c390899700ea12244b984490a7e3fac06081eb18f6105c27a80e3214e0fcc20e909910aa11041288df281c711246d740c18892278a00fc7f7091207f476c8a67272e399475b84170236058a008c721101a01cc71c81790cda010400f8c3f03d63bec0bf8e2303ae0044071401f8e4220342f080731c72007c0608e1b201a075c0a686cf02a2388c074877f209a370c9ba810710a50536390880d0bc201cc00f8e390182386c80681d70faa24e43bf8dc326ea214c34f85c502990546390880d1e6e007a0a6cf371c4503a6244832118b6388a060c4f502be122439087050182120406888d5097a053442d81a91b861b9c49c83b7039e09ea039c72103da1fbc404880d0bbe01cc3a2872b0e861a34702859d201a3b4470f8af326023c1c6214073885e2024039866d043d01ce07687ef10121c844068a2d03da01cc62181eb0ea6030c103817f02ca14aa039c7ef12fe20240a88e270e4220341128bab09ea07b42ef815f00e640340eb8075082e0b941714073844a2eac0398373199101ce4bf859501d201cc66441518e42203479b81ec81d3387c06880e9250e4d0c1db81a903f6371a08dc1fd023500c60188079160601cc5db4121824253340a84079806226c403c8136851f381c0688c3484a341340db830f04a1069610b81a4822304446fe4251a8520a5433542378b6a156210fc04115e5046e08d92f082f7465c64991ae82c745241fa916e82a71b1c35d858a826f010454a412980b200a2020c005010e00140948197015601041128a88825300143fb87ef15dd0106002805f0bbe02ac21790bb12ba2bbc5728ae30f2e11dc588889304a2054c0b180410a1e05ec5734041800a010454d842f15ca175429a90bb15c625741008ae7026e12040948adb02a21f7c10f42018baa) (ReplayFast.packedGroup 6 0x371202fc0051b81013602680d70b4d01362ee85e1000a143c02f874b04ea018413f8759038e2944073806503b24904303856d009a01440509279064e0bfc11983e080cb017c3a5850b0eb209fc11888ea80c3183c306856912b1017e06b93ba80b31e4c3ea4057812a1dcc3b481390ec9014e00283c6809f0224018404d8c4e08440d2401b9a72006a018c057002201640268e611b9e014c0278225176e017c7328f471a7200c202fc053009e01640088e611cca01640268c4d00364c74497405780220164730805f00ae016473387ff0099017e02c8e6480af01340c0805680a7014c026405b8156003a02cc04d00b6016405581c480b7015c02640598fee01360028111000a10bc6fb8061009a08945ce805b1866016457180651c06017c3d687b91b7206ac2ad85d51e6e37ea02fc00500ca380c02f82151bfd01960028e010fce381202cc0051a720162030c0051c0a01840bb8e0280c300147028225173a016c61980611b7206ac3d993750792214c02c80051c0a10bc6fb8225173a016c619815f0bee1784287903b1c02181c6fd87970ad2069c43740618bc21ee43ec8a51000a016202fc00503ad0046002801080b70014082801b00b300446ff4057809e014e40587f91cc9013e72e8005009e37f2028c0c30379013e3f98e58809b39340028df90fe6393a021c0050f720f1a020c005197a2fb41828b54807f08942178bbe806f057c7e7402f800a2032016c5b71935008e99e83b2801b06ec4884003800a017c2f092ab044a04dc00d842f001a1f5449c877f043e04840558b03161e2a9c57083ad10a61a7c001400d8bc24aac1128137085e1b74372821f01562c0c5878975001a143c81d81691126247420b820102ad003600d80ab154e057c2f092ab1606164c2178b0f0d9e2c6c23b8893166e135c24084370a6a175420b81748013049478f40038b8a0c844494001800200240b18041158100060b1800900020014112813700460db4903800d000648ac1c1802d165e0b2c8f482a305320a349a5920f15be0eec551402d8012008c0068809032d008e0b18009000a087a006c005000200240b1821f015608942f092ab00f22c0a004c001001a00248f480032456058c80a9017044a178401190f101de42b48ba80390c0a071c016802f0e421d4421792ab244a02bc2939397011a486402e805b0c8247143bb82d105121ea41f78b87240e0d04907402f805a008c87891750386003430285e1044a00248f480ef215a00e400680032456058c80a901724da01cc33386830cfe48948e2805b0346092c3a2808d10e2112423288f32432190434c402d8bc200248f4802321e245d400680ef215a08948068d328047008c0f5917480470034001922b098e178400491e9012a058c80a901705620adc2c591c5013e52e408794a7009a42b412491750c0a070c52b84b90cfe1ddc936857d03721c843a8863b245a2934912400d801247a490f80f301ea43c48568001044a040a004c00d215a000c915829923a600248e2822d2352090c15292cb21e1003e1128228801b45d400491c50002000c915829923a6058c116800d001e08640e49256801f000c915800f054a43c2007d1a9240e0904965400d845a46a4001922b0532474c0b18755054a43c400680930ac648640f6859a801b11bc232922512564862004c003053e48aa001c00d243e003c017822d03e647a48e98735000643c407988a08007000c01f90ac800700bc11691e903e6474c35b800d243e1cd4021800f01ea525416a80030012220c43f88292542064403e826b238a11441598069244a3cc417d8612801b00b40178703006e00340f982bc801b013c856802d23d200dc8e280ad009e42b401691e900a203bc87882ad23a61adc8ba81d9006e471498c886b084220ec04f81b7001e058c167826d104a260c001800d070a12c41f094b900c201940bf9015202e04ec0bc817d0046481c30281e6806f45d402790ad00ae071c88681b7001e014c903817d006e2d52029c02f009e42b401691e900a2010c07790f100d2018c8ba81b70422405480b80530505015e02790ad005a47a402880ef21e20acc1f7920e80a7062c0cc8ffb06760282028c1b7005a47a4007816300a210cc9034051a2ea06dc01691e9001e00bc3818163202a405c55780010c0a07e439983ef1576483c3b0851f0cae10ea027c1b700a647140288059005a47a402791d30d6e00bc01e8703021a02dc2248465244a038c90c864102e1014e0178211005a013c028812900b200f48f4800f02c6405480b832d1ede08142d0816708be481c7fd857f05660d3c90783a11e620fac6534051805a013c8e9802f007a47a4007816321e2026402891c51ede0c8c2248465244a48643208f2d12164a8476a40518e0608ac15f404f83e600ba007c00f005b08b4017400f80a243c4017816323d2014c9038057215a013c07781df03e60c5c8e9830b221a083404c849f23f600b40074057805e010c381816300ae07cc20f4057805e07cc02992070336058c01780431b4a47a40288703202a405c8e98057244a092c8e2805d018e3fea02bc053240e064c886819b02c600bc0218da5063248b402890f1202a405c32b826f093e11a429b88772432112413e4053805e010c8f480510e06058c80a901704c2097c1239225215a47140f9832d297e)))) (q (q (ReplayFast.packedGroup 6 0x7c02e94bd0d0a00e41398073031a066c4a74067840a1774029c0b30159007e08781610632177404281a304c646248c591870d6e008a009c089000200941ed80d9056619f4a5f801300e64b64017401781120f6c7248067297e0acc0d4825500ee0a2c023801f062e067c0be4013804a036400b825f04aa43448b1911727ea195c43c86b107661a9c3e0801300b6014a00bd04120b641649fa825310f2413c35885dd061a0eca000c08905660ad41c29457001e0cf411c80170716458c869806122ee097c12980990d6e127c288911910ee21ec43e888d105e23d48bb85dd13fe00048b88199096e03cc38680d30c3224f2057c2b3011101868b1826122e5003e04482b300c2009400790d30716432a007c06101120ad40d6802528ae02bc28880ef04be098c12a8003016a44f4888800f226d02d61c5809922c645cc8bb91191daa19f44d38657062e0c6443b8013116620fa057c025297e02bc9be9172815f00941308257015e44dc1c59162815f52fc15a8025015e0e2c7aa9177040a04cc8b840afa222002c89f85dd040a1cbc056c76300090186044802528ae44d41598061219d022616e83a1004901867a78f4d00c2415c02e94bf104245748b0813304c2456c102915480c303bc12f826304aa45548ae9115001f19f432b83170686003a00bd0cf2282005c19e94bd00c1003e0398013001d005e1539135219e0ad48b0849f254221fc35b914122ae45541f8801722ba0224157817b297a415a044d15722820fc489a90cf04be094c82b911513fe17748ad915f01e61cd408d40098552084c044805d0072028c0148009011606a2044d0cf2282018682b80ef0351015e8bd911b04ae451a027c0f5005d012e055804a804b00bc027805700c202bc0128011000900962f680250036013402d8089022211640324057804a00bc00885e1000a006c217804d015630c40ba8ddd00b6015c032c15f01ea4bc202dc1430321013e017804f002200140558330809f01940574027804e15fa003c195000d009607f802480971fdc0024025805e0094056805b173500960568809172d003e0d5804f033d001e0ac8608800b00bc0078007032e00140d881eb004a4c043a981350ada065426a81dd00ea032c07c883310923dc49a580b8800f02d40028157032e00bc0f580250186081c0258147000e4c043a98123032902d6062800502ae037c05a80ed0095037e002815701be051c012802e81db07ac017406d81da01b2091c0ed0415022e076808a81d703b4075407f81da01fa001c1230005013e027800282bf14940014115822a000a07ac1fd000502c60588002819f167c06740e9834e03c2070c73b02e100260d98008817f175405f40a7808a029a049c77301d1023e52887d480db11240474069889210b202fc4490d5900c62328030804f1184018402188e200c200fc46b006100662368030800b00140cb80ff0032007c049822902be01b477180f4803f0064049884525062244036806900421e5c114815f26ea017c3dc85470406009c05c817905de0edc19940198126006400f8def0fe637aa00fc477003e3acc3f98eae803f00bc0cb82250452038410e4019805e0894114801906c60d6c05c40198a8e024c01782250452057c33680030f7224742ef937903ee073c37a85f901720efc101801f02fe0bbc10380191d920c3c7be8fcd0666062c44b900d079a00dc0184019805e0bbc1df815f0cda000c3f981b5112e0f3441380370dce00c40688019133105fe336800305920872049c09318ed05be0b7939082b300c429080028287147c01840ff844a00ba06ac62b0f160562049cc730fe6024a053c4a525450166055802e80af03448148b3d01aa23541f5883701fd011e889904f01de4322017c04709aa014c0178a5100ae4f3406b876880af1354029802f14a21f542f687d901ae015a023c02f01ae00bc029866d0006294402c817f16221f542f687d9085e011c3da87b70efe02540a4868b028600c424180a68357168401841a98cda000a032c7e700c905ce2c581d102e505ee061820701c905ce2c581f7000903060608173098208d483a414d829a05ea0d3cbfb07562faa087d14520b6098c8b940a5814a043a0d2d05b22e6113c8b741718c7a05c20d1d05b20a61444831906920ca1ad439d80228103026404040cf9fca033a0ccc1990e821c9c8f54199a3ca1ca49104087a232095c8b94003810e000c0088196832b16740184191a4ae00c2011c6450f9a008c369418b8dee121c42641518f92204a002c00502a10626002828e82ff0014338417d800a0a32067c005019d036e00280da829700140a54179800a0622043c005010d011e002804682ef00144e440a7800a029a0bac00512fd05a600285a482c7001479c4157800a288a0a9c0051c25053e0028cba82830014703413b800a30d209cc0051c3504de0028e148253001470f4125800a2e82090c005197904460028dbc821b001461b410b800a2e8a084c0051c3904160028e368207001470840f5800a330a078c00517d9039e0028cc881c700145cf40dd800a2e9a063c005175102de0028b54815f00146e140ad800a2e22050c005187d024e0028c3c811b001461c4089800a308203ec005188101ee0028c4280f300145a04073800a0e0a036c0051c6101a60028e3480cb00146e34061800a) (q (ReplayFast.packedGroup 6 0x13ec0d4400fa0aa003c005c00b00274bc4017400b8e42000c00387510eae269c04180030b160004829905b20aa4144833906520be0c34123864724964164489830b2542144441240038002000c0f982770013002412182492225002600081872241000e000800703e6000c0048021001644940cd805f00fe004a005c007001200840f9800b033601fc003805f00270194017400b80064bf488b400990ea00ba001c00100064484129910e8007091c12091128003001c000817b297d00060098009000e07cc001802500160c2c000801720a5004e003800903e6002c00a8013226e097c8294015800e00240f985dd0006009432b867d04260c441808113002a0ad41cb823703950056003867d0012000c01281f30426195c08b80348007002c004800305520acc057830b1e86097c82d905307124172001c0070006002432b800b0cfa003c083802e801f001416681a88017001c004800f0016433400185dd03e6269c8a7913322921ad404c8647297621f496280150da61c840ce40158f924512005c0070cfa0aa415992bd0016022417c8024801f002400394bf06b600940f9800ba28a44cca2b8389068e451a004c0070cfa084c0048f4b1e92444c005914304b24154a5f805d001e162c0b986510072044c0ae8015003202c40368021004d006601480bd060e515c0124015807205ac09f808b0161003e00480072226002c8a1825920aa27fc8a582ab22a207a400783650009002e0049145000e19f41a1800b05520a9c8a381e300660cec155822301b5002e003867d0b16194400a81af06764af40054015800e162c328867d01120cf415994bd0017000c3ab86a68013001c004800b002a000ca5f801906760cf40444019800e19f4004858b0ca2084c0058015000605cc08994bf00320bf40094019a26e094c8884015800e00242c586510cfa084c15992bd011205cc19d834d06ae044a005c0070012162c328867d0eae00149ab82cd0015003e15581e9000e27fc3b2400b82b200ba001c28b0005002600480a3000e0aa40d480c300160394a5f400b808e095412990588013001c154867d054e07840058009067608f400e830f06b207a40d4852f0fa6011c164825520ba0a4c0a540098a5e002c15382a90352011c15c825500124172005c0a3000e52fc01c80e4800f0054003800b02c2021c00783350426017400c858b00720a9c0518057005214f401d833b0a5e058c00f403b8b1600ce29780088033001c005800f066a058400a81e90032095c7a08f3f003f00e402e82130352014408c808b03263c7c0cd818d06763fea00cc00b02c2001c007833500ba084c04380151ebe3d7489e820523020064044805707120144012812d28c649da00cc33d056a52f48c482b30cce1adc39a90d9093e12dc09e400f849608fc88e4009804a0e1c004400b8bba003c00c800b010a0ad415580888017003c00c8007002a007c0f98089056a0cf40d680010016019a00fc019000e005408781f30632068c131918723164574011913c801f005400380190bba0c640078049062e0f4400f824b224644bc39d802303e6447a011c38b0d6a008a00fd18722ba07cc89e838b0176245200cc30b0029003e898824b2315001e00a914d000e4484122911306160054003914d22420914889831922a607cc8a2913328ae00f2003c015000e0c2c8a2801522820064012800f070e0cf48a34019a28a001c00a838500e214bc15a913322a2177435b914f010a008c18c9152800f001c109914d228a00540b0805d00320cec19e91410112015c1c3802504f200e4098816f0051006687c9113006601747a48f4b297a208431591510032007c184812f00aa066c039401fa2260e14297913325ee08844124019a1f2444c0199141024e003c1c28071054e0acc89980812199003e8a09145004a003c1c382a7228d001e00a831702c2064c0398015062e058402e803b032602440458213228a0cec19e914100ae0e1c0128131074a4b840038042802b251c0308015229a450c1329055003e177400c4015802a251a030c06105da459c125912480c345340549142803f251c00f80158bba0052018c143005d007e4a3801f228a44cc0188089228e0c4c1c49153007b17748a789150f9a4a92018c03d00ba01b4899914d05660ad48669151013204cc8a58031229219042ee9145229e021422d401f83e6251a00cc947002a45348a1826520aa00f4127912100ba00640428015229a450c1329055049e448402e8947007a00643b080048033451441082b5055602248a380772265005600a801904c2092c39d806f224a018400f82b7056a0aac86883e7023644da030c94700320984037803d0496449402e8f511ea6005439d863d011601b40d580610c3e18ac333868300aa45ac0b581670d663c5c0c78097226e3b5408e887710fa070496286950fce1b4a030c01904c2251c037824b224a017401e808b00da06ac11e816b25b500660308947012a459c12f824720c644b402e803d003208f4056808b00da05ac0d581a106b60c440a2802522ba00a41c581d5227902b601e801f056a0aac8bd8089227a01de1c4834f069a02c405e8024803f04540294019807a1a0c02981150d06014c02e8f5d1ebe0254045806d003201540b38050802b45a413091868003004c0448001004a0f6c00a82b50426) (ReplayFast.packedGroup 6 0x23480f8422802710bc007802f0bc200d4003800300ea006c00f8013031205045c084e3019210dc41885ad0501004e003802f0bc200d40018075001600bc007801f02521f9c09c400f805e178401a80070006006c00f80310ffe31ec751800580ea0012004c0090725001627180c9086e00142d68be8800b01d446888d5109220dc01b83f70201000e00081c7005e178401a82250036007c00380030009002e8149305270d001621780e300f204942ec9029119e231c8198415082e0e4c0854003805e1f0411281e4800300bc2f08035044a001c9788efb00160014000801700fe0692000c005018600bc2f08207006a182c112801b003e001c0008029004e00ac56e80212532025418a8aa9025604d418e814700060552000c02f0bc200d4112800700fe000482d80750575001601785e100264bc40078029006a005477d800b0009004e00a80c3005e1784103860b006a089400d801f000e0254009801d004e00ac9e6802d025604d418a8155063a051c18d80038b1601fc2b685690476033c0358003055a0f9c020401d805e08940008291000201fc3e4830d229e01d41fa80b68027005401785e1006a3bec0058013000b00bc2f08035044a001c03f801b003e000408f800507ea009409a80408027025400e802e800f00bc02780330025000e0a68002800b00141c28006803b0074002403580b60012019c15f000900c602c80048057023c002401b80360012012d277004900a65288004804f08540024023870a05da010cb11000900661c28168802f1d74002400f8eae0012006c9390049001e026802501d2001c05583ab1a19001e00380e70f8e0482005c045085e01a2004c4a5008a0334034865f07bd000e00180d7000600240ed90808013001400c909f00164284393909b0e46427400490a3212a1f348378003058e06a47738eeb134e42640c2885d10c6008c95086b1091e122c24f83b301f60e3c1c6883511dd002e001800b0546425a005c019213e002485190950f9a000c14c82a52102410c1c492a500550026004908103b6000a004c019213e1ad4010906f0c92002c32f800910ee21f494692c5122241242a58937014e122484d873d0da900260068019213e0024431802b001d002600c909f004241bc4888008801f410c84a8003002e0e2400740178d62006484f909500060b1c0d48ee71dd64bbc04d809d07661f0c3e780f711dd0036010906f212a423c1c582688017008483790952132009c006909d0032002c84f400d842e006484f9099001a123484d80030eba00140ad80930546005a006d099004200348379095004f423c1c5818510ba4a84134400d804241bc00c909f212a0c5482487c9001900861168002803307c4001401784ce425400b9096801f0a8484b400b801e000a004c3152091000e0d49095210e000c34580212142002484d800b213e1ca40028031005e0fd43e480190302023c012877f009a10bc00d8225004e0484092810d027210d40944027886e009c05b80e301ba01e492793152079009e2c989072612028403d9273127e10fa00cc04d0065002e004909b0006008485090870eae002a004c0030042428484381a9212a13541438735000a00bc1fa842f009a002400c9079004e0ab41799080804f42840d490970fc6054c26e8128803300bc04f81a900c61d4c0754009a10e4164001802121421cd40028009038e17740e88327063e009c4ef40098006008485090870e6a49c400240038352006484d8287000603040e685dd056e014a001c019210e06a484d8287213a00a484f80530012000c158858a800707cc8408003056e41e2014d087213a006484d8747000a41642ee906f0dde07440df80c3038e4124193831f0306199c212844b019a426200cc0190bba0064108909d210e06a484a909f0e76001401482c9039a00bc0a18693006a19843e487610d0605b40824035a12a428c04787cd020900ce08482250036031c59e807c8053421c84e909f0e7600140d49095005e050c026822500360fd409080b7167a03c200cd09d210e425483780c10c86006484f83f502a100668378643210e07a484080190e8a001200cd0950e421d3400c90a0804f19f40b2400f81ae003a011d09510ce4b140f8909f0f9a1bfa010d0590042008c0528eed1dd2295c0e38a0f01260c9a011d08700421d4400285dd0e7e427a010d0872136008484d90870cee42543a58095213e00bc3e483f5248210bc9bf9099091a040c9e6816c80431d240024017806a005a00fc04d000900762ef8a5101aa2c440a4401987ea0b4a00bc3890049005606b8004801f1cdc002400b8e660012004c74109de13e42718005085e33740268cda800f10bc0a740038d6a0382000c0010006002c004800f000e00541249127223e44ac2ee8319225e0c2c89887410046448a00ac00b0012003c18b80030029001e0058009001e0c5c0018007002b0054012830b01b249da00ac003001e002c004830b28ad001e00580090002092400385dd225d001e000800700160024007831721ee000c88f912706320c2c4d39131224644a432287cd0a860e2c3b7878525661df2007c00b0002003c124825f2249003e0058001224209348a1400b8016001c02f800b000a0054166800f022a005c0034015801e001c00586232296005400bc0210c1e00ba00ac00b000a))) (q (ReplayFast.packedGroup 3 0xbc2f08035001e0e4c0018225000e138c00480d1000a002c814807511aa216c41b80fd017e2f3c085802903a60032002c42f0012000c01785e1006a001c009803f000a040a009c42f000e0024068802f0bc200d42718225005200340118ca510622e045e0804b01c500262178003005e178401a822500360024009813b00623162009c585000e138c20b8285273e01d43bf802b1695002600081c7005e178401a800f0726006c004803118d1003e217804500d2033432f8ef8801300040e3802f0bc200d400d808d00124902001c42f0002071c01785e1006a006c00f8007000601d42c9800f0026043409d82850bb2) (q (ReplayFast.packedGroup 2 0x6c00f800500060004086803118bd000e2178005005e007c0a080311ce10006002802f0006007c000810900623a92000c02f0bc200d40028001038e003c1c98225003e00a4015800d0efe00640038125026e0b7c1d6400780520034002802f0bc200d4112801f000e00c45e380751e8e3a8a002c001038e) (ReplayFast.packedGroup 0 0x11005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36603 : (runProg 6 (evenMask 217) (s36603,get4 s36603 0) p36603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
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
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 33] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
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
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h64 h70 h78 h84 h87 h90 h94 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3278 64),Z6552,(R u1 Z3 1)⟩,⟨Z820,Z4528,(R Z7734 u94 94),Z820⟩,⟨(R Z1672 u94 94),(R Z5212 u22 22),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u64 Z2449 64),(R Z5758 u124 124),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z166,Z3546,Z6808,Z166⟩,⟨Z1125,(R (R Z4728 u124 124) u127 127),Z1125,Z1125⟩,⟨(R u45 Z1892 45),(R (R Z5316 u22 22) u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2613 113),(R Z5831 u127 127),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3763,(R Z7206 u94 94),(R (R Z379 u6 6) u16 16)⟩,⟨(R u90 Z1287 90),Z4874,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2074,(R (R Z5411 u84 84) u127 127),Z2074,Z2074⟩,⟨Z2786,Z6016,Z2786,Z2786⟩⟩,⟨⟨(R Z587 u16 16),Z4084,(R Z7383 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1451 90),Z4998,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2242,Z5659,Z2242,Z2242⟩,⟨Z2958,Z6340,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3328,Z6608,(R u65 Z27 65)⟩,⟨(R Z907 u26 26),Z4572,(R Z7784 u94 94),(R Z907 u26 26)⟩,⟨Z1756,Z5258,Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z5774,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3599,Z6845,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1182 87),Z4780,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u70 Z1979 70),(R (R Z5360 u84 84) u124 124),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2660,(R Z5850 u124 124),Z2660,Z2660⟩⟩,⟨⟨Z399,Z3820,(R Z7308 u16 16),Z399⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4891 u124 124),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2093,(R Z5455 u22 22),Z2093,Z2093⟩,⟨Z2840,Z6156,Z2840,Z2840⟩⟩,⟨⟨Z614,Z4216,(R Z7453 u94 94),Z614⟩,⟨(R Z1513 u94 94),Z5014,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2277 107),Z5694,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3057 64),Z6402,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3418,(R Z6732 u16 16),(R u70 (R u65 Z66 65) 70)⟩,⟨Z991,(R Z4618 u127 127),Z991,Z991⟩,⟨(R u107 Z1819 107),Z5275,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),Z5791,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u70 Z289 70),Z3656,Z6871,(R u70 Z289 70)⟩,⟨(R u87 Z1198 87),(R (R Z4798 u84 84) u127 127),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2022,(R Z5377 u84 84),Z2022,Z2022⟩,⟨(R u113 Z2714 113),(R Z5866 u124 124),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3863,(R Z7332 u16 16),(R (R Z485 u14 14) u26 26)⟩,⟨Z1393,Z4927,Z1393,Z1393⟩,⟨Z2174,(R (R Z5478 u22 22) u124 124),Z2174,Z2174⟩,⟨Z2856,(R Z6236 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u109 Z664 109),(R Z4282 u84 84),(R Z7533 u94 94),(R u109 Z664 109)⟩,⟨Z1579,(R Z5035 u127 127),Z1579,Z1579⟩,⟨(R u109 Z2322 109),Z5713,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,Z6436,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3491,(R Z6773 u16 16),(R u65 Z125 65)⟩,⟨Z1007,Z4680,Z1007,Z1007⟩,⟨Z1873,Z5298,Z1873,Z1873⟩,⟨(R u113 Z2557 113),(R Z5813 u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z341,Z3712,(R Z7098 u94 94),Z341⟩,⟨(R u87 Z1235 87),(R Z4858 u127 127),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2055,(R (R Z5394 u84 84) u124 124),Z2055,Z2055⟩,⟨Z2768,Z5980,Z2768,Z2768⟩⟩,⟨⟨(R u43 Z521 43),Z4012,(R Z7350 u16 16),(R u43 Z521 43)⟩,⟨Z1418,(R Z4948 u84 84),Z1418,Z1418⟩,⟨(R u43 Z2223 43),(R Z5495 u22 22),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2888 u128 128),(R Z6280 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z774,(R Z4356 u22 22),(R Z7652 u94 94),Z774⟩,⟨(R Z1621 u127 127),(R Z5054 u124 124),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5740 u124 124),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u64 Z3216 64),Z6484,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3282 64),(R Z6572 u94 94),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4542 u124 124),(R Z7738 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1676 u128 128),(R Z5217 u22 22),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨Z2483,Z5762,Z2483,Z2483⟩⟩,⟨⟨Z185,Z3553,(R Z6820 u94 94),Z185⟩,⟨(R u70 Z1133 70),Z4741,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1943,(R (R Z5320 u22 22) u84 84),Z1943,Z1943⟩,⟨Z2626,(R Z5835 u124 124),Z2626,Z2626⟩⟩,⟨⟨Z384,Z3774,(R Z7259 u94 94),Z384⟩,⟨Z1306,Z4879,Z1306,Z1306⟩,⟨Z2078,(R (R Z5415 u84 84) u124 124),Z2078,Z2078⟩,⟨Z2808,Z6112,Z2808,Z2808⟩⟩,⟨⟨Z596,Z4100,(R Z7389 u16 16),Z596⟩,⟨Z1468,Z5002,Z1468,Z1468⟩,⟨(R u43 Z2246 43),Z5668,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2978,Z6356,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,Z6624,(R u65 Z34 65)⟩,⟨(R Z932 u84 84),(R Z4580 u124 124),(R Z7789 u94 94),(R Z932 u84 84)⟩,⟨Z1774,Z5263,Z1774,Z1774⟩,⟨(R u113 Z2511 113),Z5779,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3606,(R Z6850 u94 94),(R u65 Z232 65)⟩,⟨(R u87 Z1186 87),(R (R Z4784 u22 22) u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u70 Z1987 70),(R Z5364 u84 84),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2677 u84 84),(R Z5854 u124 124),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3825,(R Z7313 u16 16),(R u65 Z434 65)⟩,⟨Z1360,(R Z4895 u124 124),Z1360,Z1360⟩,⟨Z2097,(R (R Z5463 u22 22) u127 127),Z2097,Z2097⟩,⟨Z2844,Z6180,Z2844,Z2844⟩⟩,⟨⟨Z618,Z4232,(R Z7457 u94 94),Z618⟩,⟨(R Z1517 u94 94),Z5019,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2301 45),Z5700,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3070 64),Z6412,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,Z6754,(R u65 Z70 65)⟩,⟨Z995,(R Z4640 u124 124),Z995,Z995⟩,⟨Z1837,(R Z5282 u124 124),Z1837,Z1837⟩,⟨(R u49 Z2529 49),Z5797,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u70 Z296 70),Z3674,(R Z7053 u16 16),(R u70 Z296 70)⟩,⟨Z1218,(R Z4808 u22 22),Z1218,Z1218⟩,⟨Z2038,(R (R Z5381 u84 84) u127 127),Z2038,Z2038⟩,⟨(R u113 Z2725 113),(R (R Z5870 u124 124) u127 127),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3875,(R Z7336 u16 16),(R u78 Z492 78)⟩,⟨Z1398,(R Z4934 u124 124),Z1398,Z1398⟩,⟨Z2178,(R Z5483 u22 22),Z2178,Z2178⟩,⟨(R u64 Z2860 64),(R Z6246 u16 16),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z4290 u84 84),(R Z7537 u94 94),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1588,Z5042,Z1588,Z1588⟩,⟨(R u109 Z2326 109),Z5721,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3173 64),Z6444,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3498,(R Z6777 u16 16),(R u65 Z130 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z4696,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1879,(R Z5302 u127 127),Z1879,Z1879⟩,⟨(R u49 Z2576 49),Z5817,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3721,(R Z7137 u94 94),(R u87 Z346 87)⟩,⟨Z1242,Z4862,Z1242,Z1242⟩,⟨Z2059,(R Z5399 u84 84),Z2059,Z2059⟩,⟨Z2773,Z5990,Z2773,Z2773⟩⟩,⟨⟨(R u107 Z545 107),Z4036,(R Z7358 u16 16),(R u107 Z545 107)⟩,⟨Z1422,(R Z4954 u22 22),Z1422,Z1422⟩,⟨(R u107 Z2228 107),(R Z5499 u22 22),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2892 u128 128),Z6298,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z4360 u22 22) u124 124),(R Z7656 u94 94),(R u78 Z806 78)⟩,⟨(R u64 Z1629 64),(R Z5196 u84 84),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u109 Z2363 109),(R Z5746 u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3266 64),Z6504,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R Z6582 u94 94),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4552 u127 127),(R Z7773 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5247,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),Z5766,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3572,(R Z6830 u94 94),(R Z191 u84 84)⟩,⟨(R Z1143 u94 94),(R Z4748 u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1964,(R (R (R Z5324 u22 22) u84 84) u124 124),Z1964,Z1964⟩,⟨Z2647,Z5841,Z2647,Z2647⟩⟩,⟨⟨(R u70 Z390 70),Z3800,(R Z7294 u16 16),(R u70 Z390 70)⟩,⟨(R u90 Z1341 90),Z4883,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2084,(R Z5444 u22 22),Z2084,Z2084⟩,⟨(R Z2812 u23 23),Z6124,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z603,(R Z4112 u124 124),Z7401,Z603⟩,⟨Z1477,Z5006,Z1477,Z1477⟩,⟨(R u43 Z2250 43),(R Z5677 u124 124),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2990 90),(R Z6368 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,Z6656,(R u1 Z39 1)⟩,⟨(R Z959 u23 23),Z4592,Z7833,(R Z959 u23 23)⟩,⟨Z1781,(R Z5267 u127 127),Z1781,Z1781⟩,⟨(R u113 Z2516 113),(R Z5783 u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3633,(R Z6854 u94 94),(R u70 Z276 70)⟩,⟨(R u87 Z1190 87),(R Z4790 u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1996,(R Z5369 u84 84),Z1996,Z1996⟩,⟨Z2681,Z5858,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z449 65),Z3845,(R Z7318 u16 16),(R u65 Z449 65)⟩,⟨Z1371,Z4899,Z1371,Z1371⟩,⟨Z2101,(R Z5467 u22 22),Z2101,Z2101⟩,⟨(R u64 Z2848 64),Z6196,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4244 u124 124),(R Z7503 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5025,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2313 109),(R Z5704 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3115 45),Z6420,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,(R Z6765 u16 16),(R u1 Z91 1)⟩,⟨Z999,Z4652,Z999,Z999⟩,⟨Z1856,Z5287,Z1856,Z1856⟩,⟨(R u113 Z2549 113),Z5803,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z309,Z3683,(R Z7058 u16 16),Z309⟩,⟨(R (R Z1222 u22 22) u23 23),Z4838,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2047,(R Z5385 u84 84),Z2047,Z2047⟩,⟨Z2748,Z5906,Z2748,Z2748⟩⟩,⟨⟨(R u78 Z498 78),Z3886,(R Z7340 u16 16),(R u78 Z498 78)⟩,⟨Z1404,(R Z4940 u84 84),Z1404,Z1404⟩,⟨Z2204,(R (R Z5487 u22 22) u127 127),Z2204,Z2204⟩,⟨Z2872,(R Z6254 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R Z747 u16 16),(R Z4300 u84 84),(R Z7600 u94 94),(R Z747 u16 16)⟩,⟨(R u87 Z1600 87),(R Z5046 u127 127),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2331 45),Z5728,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3189,(R Z6458 u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z156,Z3506,(R Z6784 u94 94),Z156⟩,⟨(R Z1068 u23 23),(R Z4708 u127 127),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1883,(R Z5306 u127 127),Z1883,Z1883⟩,⟨(R u49 Z2587 49),(R Z5822 u127 127),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z360,Z3737,(R Z7141 u94 94),Z360⟩,⟨(R Z1275 u26 26),Z4866,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2063,(R Z5403 u84 84),Z2063,Z2063⟩,⟨Z2777,(R Z5996 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u107 Z556 107),(R Z4040 u124 124),(R (R Z7364 u16 16) u94 94),(R u107 Z556 107)⟩,⟨Z1432,(R Z4960 u22 22),Z1432,Z1432⟩,⟨(R u107 Z2234 107),(R (R Z5503 u22 22) u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2921 113),Z6312,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z812,Z4488,Z7674,Z812⟩,⟨Z1636,(R Z5200 u84 84),Z1636,Z1636⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5750 u124 124),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u64 Z3270 64),Z6524,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3322,(R Z6592 u94 94),(R u65 Z23 65)⟩,⟨Z883,Z4558,(R Z7778 u94 94),Z883⟩,⟨Z1748,Z5254,Z1748,Z1748⟩,⟨(R u49 Z2496 49),Z5770,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3582,Z6841,(R u1 Z206 1)⟩,⟨(R u87 Z1178 87),Z4773,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1968 u6 6),(R Z5353 u84 84),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2651,(R Z5846 u127 127),Z2651,Z2651⟩⟩,⟨⟨(R u70 Z394 70),Z3814,(R (R Z7298 u16 16) u94 94),(R u70 Z394 70)⟩,⟨(R u90 Z1348 90),Z4887,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2089,(R Z5449 u22 22),Z2089,Z2089⟩,⟨(R u87 Z2820 87),Z6140,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z610,(R Z4120 u127 127),(R Z7425 u94 94),Z610⟩,⟨Z1505,Z5010,Z1505,Z1505⟩,⟨(R u107 Z2270 107),(R Z5686 u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3009 43),Z6384,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3412,Z6680,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z980 87),(R Z4609 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u43 Z1792 43),Z5271,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2521 113),(R (R Z5787 u124 124) u127 127),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3641,Z6864,(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1194 87),(R Z4794 u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2017,(R Z5373 u84 84),Z2017,Z2017⟩,⟨(R u49 Z2700 49),(R Z5862 u127 127),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z474,Z3854,(R (R Z7323 u16 16) u94 94),Z474⟩,⟨Z1387,(R Z4903 u127 127),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5472 u22 22) u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,Z6212,Z2852,Z2852⟩⟩,⟨⟨(R u109 Z657 109),(R Z4272 u84 84),Z7526,(R u109 Z657 109)⟩,⟨Z1573,Z5030,Z1573,Z1573⟩,⟨(R u109 Z2317 109),Z5708,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3141 109),Z6428,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,(R Z6769 u16 16),(R u65 Z115 65)⟩,⟨Z1003,Z4668,Z1003,Z1003⟩,⟨Z1863,(R Z5291 u127 127),Z1863,Z1863⟩,⟨(R u113 Z2553 113),(R Z5808 u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z331,Z3694,(R Z7063 u16 16),Z331⟩,⟨(R Z1227 u22 22),(R Z4848 u127 127),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2051,(R (R Z5389 u84 84) u127 127),Z2051,Z2051⟩,⟨(R Z2759 u22 22),(R Z5968 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z3988 u84 84),(R Z7345 u16 16),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1410,(R Z4944 u84 84),Z1410,Z1410⟩,⟨(R u43 Z2214 43),(R (R Z5491 u22 22) u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2879,(R Z6264 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z758,(R (R Z4312 u84 84) u127 127),(R Z7643 u94 94),Z758⟩,⟨(R u87 Z1606 87),(R Z5050 u127 127),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2337 45),(R Z5735 u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3208 u94 94) u128 128),Z6468,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z161,Z3522,Z6796,Z161⟩,⟨(R u87 Z1082 87),(R Z4720 u127 127),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1887,(R Z5310 u124 124),Z1887,Z1887⟩,⟨(R u113 Z2603 113),Z5826,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3758,(R Z7176 u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R u90 Z1281 90),Z4870,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2067,(R (R Z5407 u84 84) u127 127),Z2067,Z2067⟩,⟨Z2782,Z6006,Z2782,Z2782⟩⟩,⟨⟨Z565,(R Z4048 u127 127),(R (R Z7368 u16 16) u94 94),Z565⟩,⟨(R Z1439 u26 26),(R Z4964 u22 22),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2238 107),(R (R (R Z5507 u22 22) u124 124) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2934 113),Z6324,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z816 78),(R Z4512 u127 127),Z7682,(R u78 Z816 78)⟩,⟨Z1656,(R (R Z5205 u84 84) u124 124),Z1656,Z1656⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5754,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u64 Z3274 64),Z6540,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3279 64),Z6556,(R u1 Z4 1)⟩,⟨Z822,Z4532,(R Z7735 u94 94),Z822⟩,⟨(R (R Z1673 u94 94) u128 128),(R Z5213 u22 22),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R Z2457 u16 16),Z5759,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z167,Z3547,(R Z6809 u94 94),Z167⟩,⟨(R u70 Z1127 70),(R Z4730 u127 127),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u109 Z1918 109),(R (R Z5317 u22 22) u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2614 113),(R Z5832 u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3764,(R Z7229 u94 94),(R u70 Z380 70)⟩,⟨Z1292,(R Z4875 u127 127),Z1292,Z1292⟩,⟨Z2075,(R (R Z5412 u84 84) u124 124),Z2075,Z2075⟩,⟨Z2787,Z6020,Z2787,Z2787⟩⟩,⟨⟨(R Z588 u16 16),Z4088,(R Z7385 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z4999 u124 124),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u43 Z2243 43),(R Z5660 u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2968 u26 26),Z6344,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3339,Z6612,(R u65 Z28 65)⟩,⟨(R (R Z908 u22 22) u26 26),Z4574,(R Z7785 u94 94),(R (R Z908 u22 22) u26 26)⟩,⟨Z1768,Z5259,Z1768,Z1768⟩,⟨(R u113 Z2508 113),(R Z5776 u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3601,Z6846,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1183 87),(R Z4781 u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1981,(R Z5361 u84 84),Z1981,Z1981⟩,⟨Z2666,(R (R Z5851 u124 124) u127 127),Z2666,Z2666⟩⟩,⟨⟨Z404,Z3821,(R Z7309 u16 16),Z404⟩,⟨(R (R u90 Z1356 90) u94 94),Z4892,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2094,(R Z5459 u22 22),Z2094,Z2094⟩,⟨Z2841,Z6160,Z2841,Z2841⟩⟩,⟨⟨Z615,Z4220,(R Z7454 u94 94),Z615⟩,⟨(R Z1514 u94 94),Z5015,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2294 u124 124),(R Z5695 u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u64 Z3063 64),Z6404,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3420,Z6738,(R u70 (R u65 Z67 65) 70)⟩,⟨Z992,(R Z4620 u127 127),Z992,Z992⟩,⟨(R u107 Z1827 107),(R Z5276 u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),Z5792,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3660,Z6872,(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1199 87),(R Z4803 u22 22),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2025,(R Z5378 u84 84),Z2025,Z2025⟩,⟨(R u113 Z2718 113),(R (R Z5867 u124 124) u127 127),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3864,(R Z7333 u16 16),(R u78 Z486 78)⟩,⟨Z1394,Z4928,Z1394,Z1394⟩,⟨Z2175,(R Z5479 u22 22),Z2175,Z2175⟩,⟨(R u64 Z2857 64),(R Z6240 u16 16),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z4284 u84 84),(R Z7534 u94 94),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1582,(R Z5039 u124 124),Z1582,Z1582⟩,⟨(R u109 Z2323 109),(R Z5714 u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3167,Z6438,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3493,(R Z6774 u16 16),(R u65 Z126 65)⟩,⟨Z1008,(R Z4682 u124 124),Z1008,Z1008⟩,⟨Z1875,Z5299,Z1875,Z1875⟩,⟨(R u113 Z2558 113),(R Z5814 u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3715,(R Z7109 u94 94),(R u87 Z343 87)⟩,⟨(R u87 Z1236 87),Z4859,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2056,(R Z5395 u84 84),Z2056,Z2056⟩,⟨Z2769,Z5984,Z2769,Z2769⟩⟩,⟨⟨(R u43 Z522 43),Z4016,(R (R Z7353 u16 16) u94 94),(R u43 Z522 43)⟩,⟨Z1419,(R (R Z4949 u84 84) u124 124),Z1419,Z1419⟩,⟨(R u43 Z2225 43),(R (R Z5496 u22 22) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2889,(R Z6284 u16 16),Z2889,Z2889⟩⟩,⟨⟨Z775,(R (R Z4357 u22 22) u124 124),(R Z7653 u94 94),Z775⟩,⟨Z1625,(R (R Z5055 u124 124) u127 127),Z1625,Z1625⟩,⟨(R u109 Z2360 109),Z5743,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3220 64),Z6488,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3283 64),(R Z6574 u94 94),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4544 u124 124),(R Z7769 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1677 u94 94) u128 128),(R Z5218 u22 22),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R Z2484 u128 128),Z5763,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R Z188 u84 84),Z3555,Z6823,(R Z188 u84 84)⟩,⟨Z1134,Z4745,Z1134,Z1134⟩,⟨Z1949,(R (R Z5321 u22 22) u84 84),Z1949,Z1949⟩,⟨Z2628,(R (R Z5836 u124 124) u127 127),Z2628,Z2628⟩⟩,⟨⟨Z385,Z3793,(R Z7260 u94 94),Z385⟩,⟨(R u90 Z1335 90),(R Z4880 u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2080,(R (R (R Z5416 u84 84) u124 124) u127 127),Z2080,Z2080⟩,⟨(R Z2809 u23 23),Z6116,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z597,Z4104,(R Z7390 u16 16),Z597⟩,⟨Z1471,Z5003,Z1471,Z1471⟩,⟨(R u43 Z2247 43),(R Z5669 u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2979 90),Z6360,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨Z35,Z3357,Z6632,Z35⟩,⟨Z936,Z4584,(R Z7791 u94 94),Z936⟩,⟨Z1778,Z5264,Z1778,Z1778⟩,⟨(R u113 Z2512 113),(R Z5780 u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3608,(R Z6851 u94 94),(R u65 Z233 65)⟩,⟨(R u87 Z1187 87),(R Z4787 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u70 Z1988 70),(R Z5365 u84 84),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R (R Z2678 u84 84) u124 124),Z5855,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z3830,(R Z7314 u16 16),(R u65 Z437 65)⟩,⟨Z1361,Z4896,Z1361,Z1361⟩,⟨Z2098,(R Z5464 u22 22),Z2098,Z2098⟩,⟨(R u64 Z2845 64),Z6182,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4234,(R Z7458 u94 94),(R u45 Z634 45)⟩,⟨Z1523,(R Z5020 u127 127),Z1523,Z1523⟩,⟨(R u45 Z2308 45),(R Z5701 u127 127),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3076,(R Z6414 u94 94),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3436,(R Z6755 u94 94),(R u65 Z71 65)⟩,⟨Z996,Z4644,Z996,Z996⟩,⟨Z1849,Z5283,Z1849,Z1849⟩,⟨(R u49 Z2530 49),Z5798,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3675,(R Z7055 u16 16),Z300⟩,⟨Z1219,(R Z4809 u22 22),Z1219,Z1219⟩,⟨Z2043,(R Z5382 u84 84),Z2043,Z2043⟩,⟨(R u113 Z2726 113),(R Z5871 u127 127),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3881,(R Z7337 u16 16),(R u90 Z495 90)⟩,⟨Z1399,Z4935,Z1399,Z1399⟩,⟨Z2201,(R Z5484 u22 22),Z2201,Z2201⟩,⟨Z2867,(R Z6248 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z4292 u84 84),(R Z7569 u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1591,Z5043,Z1591,Z1591⟩,⟨(R u109 Z2327 109),(R Z5722 u124 124),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u64 Z3174 64),Z6452,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨Z139,Z3500,Z6779,Z139⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4698 u124 124),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1880,Z5303,Z1880,Z1880⟩,⟨(R u49 Z2577 49),Z5818,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z348,Z3724,(R Z7138 u94 94),Z348⟩,⟨Z1247,Z4863,Z1247,Z1247⟩,⟨Z2060,(R (R Z5400 u84 84) u124 124),Z2060,Z2060⟩,⟨Z2774,Z5991,Z2774,Z2774⟩⟩,⟨⟨(R u107 Z548 107),(R Z4037 u124 124),(R Z7359 u16 16),(R u107 Z548 107)⟩,⟨Z1423,(R Z4956 u22 22),Z1423,Z1423⟩,⟨(R u107 Z2229 107),(R (R Z5500 u22 22) u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2893,Z6300,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z807 78),(R Z4364 u22 22),(R Z7657 u94 94),(R u78 Z807 78)⟩,⟨Z1630,(R Z5197 u84 84),Z1630,Z1630⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5747 u124 124),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u64 Z3267 64),Z6508,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R Z6584 u94 94),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4553,(R Z7774 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5248,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2491 49),(R Z5767 u127 127),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3574,Z6833,(R Z192 u84 84)⟩,⟨(R u87 Z1175 87),Z4749,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1965 u6 6),(R (R Z5325 u22 22) u84 84),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2648,(R Z5842 u127 127),Z2648,Z2648⟩⟩,⟨⟨(R u70 Z391 70),Z3810,(R Z7295 u16 16),(R u70 Z391 70)⟩,⟨(R u90 Z1342 90),Z4884,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2085,(R Z5445 u22 22),Z2085,Z2085⟩,⟨Z2816,Z6132,Z2816,Z2816⟩⟩,⟨⟨Z605,Z4115,(R Z7402 u94 94),Z605⟩,⟨Z1481,Z5007,Z1481,Z1481⟩,⟨(R u43 Z2251 43),Z5678,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2991 90),Z6372,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3394,Z6660,(R u1 Z43 1)⟩,⟨Z960,Z4596,Z7834,Z960⟩,⟨Z1782,Z5268,Z1782,Z1782⟩,⟨(R u113 Z2518 113),Z5784,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3635,Z6857,(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1191 87),(R Z4791 u84 84),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1997,(R (R Z5370 u84 84) u124 124),Z1997,Z1997⟩,⟨(R u49 Z2682 49),(R Z5859 u127 127),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,Z3847,(R Z7320 u16 16),Z455⟩,⟨Z1383,(R Z4900 u127 127),Z1383,Z1383⟩,⟨Z2102,(R Z5468 u22 22),Z2102,Z2102⟩,⟨(R u64 Z2849 64),(R Z6198 u94 94),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4248,Z7507,(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5026 u124 124),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2314 109),(R Z5705 u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3121 45),Z6422,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,(R Z6766 u16 16),(R u1 Z100 1)⟩,⟨Z1000,Z4656,Z1000,Z1000⟩,⟨Z1858,Z5288,Z1858,Z1858⟩,⟨(R u113 Z2550 113),(R Z5804 u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3684,(R (R Z7059 u16 16) u94 94),(R Z323 u23 23)⟩,⟨(R (R Z1223 u22 22) u23 23),Z4844,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2048,(R Z5386 u84 84),Z2048,Z2048⟩,⟨(R Z2756 u22 22),Z5960,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u90 Z501 90),Z3892,(R Z7341 u16 16),(R u90 Z501 90)⟩,⟨Z1407,(R Z4941 u84 84),Z1407,Z1407⟩,⟨Z2206,(R Z5488 u22 22),Z2206,Z2206⟩,⟨Z2873,(R Z6256 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4302 u84 84) u124 124),(R Z7601 u94 94),(R Z748 u16 16)⟩,⟨Z1601,Z5047,Z1601,Z1601⟩,⟨(R u45 Z2332 45),(R Z5729 u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3205 u128 128),(R Z6460 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3517,Z6787,Z158⟩,⟨(R u87 Z1070 87),(R Z4712 u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1884,(R Z5307 u124 124),Z1884,Z1884⟩,⟨(R u49 Z2588 49),Z5823,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z363,Z3738,(R Z7142 u94 94),Z363⟩,⟨(R Z1276 u26 26),(R Z4867 u127 127),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2064,(R Z5404 u84 84),Z2064,Z2064⟩,⟨Z2778,Z6000,Z2778,Z2778⟩⟩,⟨⟨(R u107 Z557 107),Z4044,(R (R Z7365 u16 16) u94 94),(R u107 Z557 107)⟩,⟨Z1433,(R Z4961 u22 22),Z1433,Z1433⟩,⟨(R u107 Z2235 107),(R Z5504 u22 22),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2924 113),(R Z6314 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z813,Z4498,Z7675,Z813⟩,⟨(R u64 Z1638 64),(R Z5201 u84 84),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5751 u124 124) u127 127),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u64 Z3271 64),Z6528,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3324,(R Z6594 u94 94),(R u65 Z24 65)⟩,⟨(R (R Z904 u22 22) u26 26),Z4560,(R Z7779 u94 94),(R (R Z904 u22 22) u26 26)⟩,⟨Z1749,(R Z5255 u124 124),Z1749,Z1749⟩,⟨(R u49 Z2499 49),(R Z5771 u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3583,Z6842,(R u1 Z211 1)⟩,⟨(R u87 Z1179 87),Z4774,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1969 u6 6),(R Z5355 u84 84),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2652,(R Z5847 u124 124),Z2652,Z2652⟩⟩,⟨⟨(R u70 Z395 70),Z3816,(R Z7299 u16 16),(R u70 Z395 70)⟩,⟨(R u90 Z1349 90),(R Z4888 u127 127),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2090,(R Z5450 u22 22),Z2090,Z2090⟩,⟨(R u87 Z2823 87),Z6144,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z611,(R Z4192 u84 84),Z7429,Z611⟩,⟨Z1506,(R Z5011 u127 127),Z1506,Z1506⟩,⟨(R u107 Z2272 107),Z5688,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3018 43),Z6388,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3413,Z6684,(R u65 Z63 65)⟩,⟨(R u87 Z981 87),(R Z4611 u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u43 Z1793 43),Z5272,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2522,(R Z5788 u127 127),Z2522,Z2522⟩⟩,⟨⟨(R u70 Z285 70),Z3652,Z6867,(R u70 Z285 70)⟩,⟨(R u87 Z1195 87),(R Z4795 u84 84),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2018,(R Z5374 u84 84),Z2018,Z2018⟩,⟨(R u113 Z2708 113),(R Z5863 u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3860,(R Z7324 u16 16),(R (R Z480 u14 14) u26 26)⟩,⟨Z1388,(R Z4921 u84 84),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5475 u22 22),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,Z6216,Z2853,Z2853⟩⟩,⟨⟨(R u109 Z659 109),(R Z4276 u84 84),Z7529,(R u109 Z659 109)⟩,⟨Z1575,Z5032,Z1575,Z1575⟩,⟨(R u109 Z2319 109),Z5709,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3150 109),Z6430,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3467,(R (R Z6770 u16 16) u94 94),(R u65 Z116 65)⟩,⟨Z1004,(R Z4670 u127 127),Z1004,Z1004⟩,⟨Z1866,Z5293,Z1866,Z1866⟩,⟨(R u113 Z2554 113),Z5809,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3707,(R Z7066 u16 16),(R u87 Z332 87)⟩,⟨(R u87 Z1229 87),Z4849,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2052,(R Z5390 u84 84),Z2052,Z2052⟩,⟨(R Z2760 u22 22),Z5972,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u90 Z505 90),Z4008,(R Z7347 u16 16),(R u90 Z505 90)⟩,⟨Z1411,(R Z4945 u84 84),Z1411,Z1411⟩,⟨(R u43 Z2216 43),(R Z5492 u22 22),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2882,(R Z6272 u16 16),Z2882,Z2882⟩⟩,⟨⟨Z767,(R Z4340 u22 22),Z7647,Z767⟩,⟨(R u87 Z1609 87),(R Z5051 u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2356 109),Z5736,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3209 u94 94),Z6472,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z162,Z3524,(R Z6797 u94 94),Z162⟩,⟨(R u87 Z1083 87),(R Z4722 u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1888,(R (R Z5311 u124 124) u127 127),Z1888,Z1888⟩,⟨(R u113 Z2604 113),(R Z5827 u127 127),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z376 u6 6),Z3759,(R (R Z7179 u16 16) u94 94),(R Z376 u6 6)⟩,⟨(R u90 Z1283 90),Z4871,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2068,(R Z5408 u84 84),Z2068,Z2068⟩,⟨Z2783,Z6007,Z2783,Z2783⟩⟩,⟨⟨Z567,Z4056,(R Z7372 u16 16),Z567⟩,⟨(R u90 Z1440 90),(R (R Z4965 u22 22) u127 127),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2239 107),(R (R Z5508 u22 22) u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2937 113),Z6328,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z817 78),Z4516,(R Z7701 u94 94),(R u78 Z817 78)⟩,⟨Z1657,(R Z5206 u84 84),Z1657,Z1657⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5755,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u64 Z3275 64),Z6544,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3280 64),Z6560,(R u1 Z5 1)⟩,⟨Z823,Z4536,(R Z7736 u94 94),Z823⟩,⟨(R (R Z1674 u94 94) u128 128),(R Z5215 u22 22),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨Z2479,(R Z5760 u127 127),Z2479,Z2479⟩⟩,⟨⟨Z174,Z3548,Z6812,Z174⟩,⟨Z1128,(R Z4732 u127 127),Z1128,Z1128⟩,⟨(R u109 Z1930 109),(R (R Z5318 u22 22) u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2616 113),Z5833,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u70 Z381 70),Z3765,(R Z7257 u94 94),(R u70 Z381 70)⟩,⟨Z1293,Z4876,Z1293,Z1293⟩,⟨Z2076,(R Z5413 u84 84),Z2076,Z2076⟩,⟨Z2795,Z6024,Z2795,Z2795⟩⟩,⟨⟨(R Z590 u16 16),Z4092,(R Z7386 u16 16),(R Z590 u16 16)⟩,⟨Z1466,Z5000,Z1466,Z1466⟩,⟨(R u43 Z2244 43),Z5661,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2971 u26 26),Z6350,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3341,Z6616,(R u65 Z30 65)⟩,⟨(R u90 Z926 90),Z4576,(R Z7787 u94 94),(R u90 Z926 90)⟩,⟨Z1769,Z5260,Z1769,Z1769⟩,⟨(R u113 Z2509 113),Z5777,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3602,(R Z6848 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1184 87),Z4782,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u70 Z1982 70),(R (R Z5362 u84 84) u127 127),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2675 u124 124),(R Z5852 u127 127),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z406,Z3822,(R Z7310 u16 16),Z406⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4893 u127 127),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2095,(R Z5460 u22 22),Z2095,Z2095⟩,⟨(R u64 Z2842 64),(R Z6172 u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z616,Z4224,(R Z7455 u94 94),Z616⟩,⟨(R Z1515 u94 94),Z5017,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2298 45),Z5698,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3065 64),Z6406,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3432,(R Z6739 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨Z993,Z4632,Z993,Z993⟩,⟨(R u107 Z1828 107),Z5280,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2527 49),(R Z5793 u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3671,Z6876,(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1200 87),(R Z4804 u22 22),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2026,(R (R Z5379 u84 84) u124 124),Z2026,Z2026⟩,⟨(R u113 Z2719 113),(R Z5868 u127 127),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3866,(R (R Z7334 u16 16) u94 94),(R u90 Z488 90)⟩,⟨Z1395,Z4932,Z1395,Z1395⟩,⟨Z2176,(R (R Z5480 u22 22) u127 127),Z2176,Z2176⟩,⟨(R u64 Z2858 64),(R Z6242 u16 16),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4286 u84 84),(R Z7535 u94 94),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1584,Z5040,Z1584,Z1584⟩,⟨(R u109 Z2324 109),Z5715,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3169 64),Z6440,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,(R Z6775 u16 16),(R u65 Z127 65)⟩,⟨Z1009,(R Z4684 u124 124),Z1009,Z1009⟩,⟨Z1876,(R Z5300 u124 124),Z1876,Z1876⟩,⟨Z2574,(R (R Z5815 u124 124) u127 127),Z2574,Z2574⟩⟩,⟨⟨Z344,Z3716,(R Z7119 u94 94),Z344⟩,⟨(R u87 Z1237 87),Z4860,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2057,(R (R Z5396 u84 84) u127 127),Z2057,Z2057⟩,⟨Z2771,Z5988,Z2771,Z2771⟩⟩,⟨⟨(R u43 Z531 43),Z4020,(R Z7354 u16 16),(R u43 Z531 43)⟩,⟨Z1420,(R Z4950 u84 84),Z1420,Z1420⟩,⟨(R u107 Z2226 107),(R Z5497 u22 22),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2890 u128 128),(R Z6288 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z776,(R (R Z4358 u22 22) u124 124),(R Z7654 u94 94),Z776⟩,⟨Z1626,(R Z5056 u127 127),Z1626,Z1626⟩,⟨(R u109 Z2361 109),(R Z5744 u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3237,Z6496,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3284 64),(R Z6576 u94 94),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4548,(R Z7771 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5219 u22 22) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2485 u128 128),Z5764,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z189,Z3557,Z6824,Z189⟩,⟨(R u70 Z1137 70),Z4746,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1955,(R (R Z5322 u22 22) u84 84),Z1955,Z1955⟩,⟨Z2645,(R Z5837 u127 127),Z2645,Z2645⟩⟩,⟨⟨Z386,Z3794,(R Z7261 u94 94),Z386⟩,⟨(R u90 Z1336 90),Z4881,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2081,(R (R Z5417 u84 84) u127 127),Z2081,Z2081⟩,⟨(R Z2810 u23 23),Z6118,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z599,Z4108,(R Z7392 u16 16),Z599⟩,⟨Z1474,Z5004,Z1474,Z1474⟩,⟨(R u43 Z2248 43),(R Z5671 u127 127),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2982 90),Z6364,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3382,Z6640,(R u1 Z37 1)⟩,⟨(R Z957 u23 23),(R Z4586 u127 127),(R Z7792 u94 94),(R Z957 u23 23)⟩,⟨Z1779,(R Z5265 u124 124),Z1779,Z1779⟩,⟨(R u113 Z2513 113),Z5781,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,(R Z6852 u94 94),(R u65 Z239 65)⟩,⟨(R u87 Z1188 87),(R Z4788 u84 84),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u70 Z1989 70),(R Z5366 u84 84),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z5856 u127 127),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3842,(R Z7315 u16 16),(R u65 Z440 65)⟩,⟨Z1362,(R Z4897 u127 127),Z1362,Z1362⟩,⟨Z2099,(R Z5465 u22 22),Z2099,Z2099⟩,⟨Z2846,Z6184,Z2846,Z2846⟩⟩,⟨⟨(R u45 Z637 45),Z4236,(R Z7459 u94 94),(R u45 Z637 45)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5023,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2310 45),(R Z5702 u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3105,(R Z6416 u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z88,Z3437,Z6758,Z88⟩,⟨Z997,(R Z4646 u127 127),Z997,Z997⟩,⟨Z1850,(R Z5284 u127 127),Z1850,Z1850⟩,⟨(R u49 Z2531 49),(R Z5799 u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z302,Z3680,(R Z7056 u16 16),Z302⟩,⟨Z1220,(R (R Z4810 u22 22) u124 124),Z1220,Z1220⟩,⟨Z2044,(R Z5383 u84 84),Z2044,Z2044⟩,⟨Z2731,(R (R Z5872 u124 124) u127 127),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z496 78),Z3884,(R Z7338 u16 16),(R u78 Z496 78)⟩,⟨Z1400,(R Z4936 u127 127),Z1400,Z1400⟩,⟨Z2202,(R (R Z5485 u22 22) u124 124),Z2202,Z2202⟩,⟨Z2869,(R Z6250 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z724,(R Z4294 u84 84),Z7584,Z724⟩,⟨(R Z1594 u23 23),(R Z5044 u124 124),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2328 109),Z5723,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3176,Z6454,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z141,Z3501,Z6781,Z141⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4700 u124 124),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1881,(R Z5304 u124 124),Z1881,Z1881⟩,⟨(R u49 Z2578 49),Z5819,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z353,Z3733,(R Z7139 u94 94),Z353⟩,⟨(R Z1253 u84 84),Z4864,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2061,(R Z5401 u84 84),Z2061,Z2061⟩,⟨Z2775,Z5992,Z2775,Z2775⟩⟩,⟨⟨(R u107 Z551 107),(R Z4038 u124 124),(R (R Z7362 u16 16) u94 94),(R u107 Z551 107)⟩,⟨Z1430,(R Z4957 u22 22),Z1430,Z1430⟩,⟨(R u107 Z2230 107),(R Z5501 u22 22),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2895 49),Z6304,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z809,(R (R Z4366 u22 22) u127 127),(R Z7658 u94 94),Z809⟩,⟨(R u64 Z1632 64),(R Z5198 u84 84),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5748,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u64 Z3268 64),Z6516,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R Z6586 u94 94),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4555,(R Z7776 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1731,Z5251,Z1731,Z1731⟩,⟨(R u49 Z2492 49),Z5768,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3575,(R Z6839 u94 94),(R Z193 u84 84)⟩,⟨(R u87 Z1176 87),(R Z4750 u127 127),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1966 u6 6),(R (R (R Z5326 u22 22) u84 84) u127 127),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2649,Z5843,Z2649,Z2649⟩⟩,⟨⟨(R u70 Z392 70),Z3811,(R Z7296 u16 16),(R u70 Z392 70)⟩,⟨(R u90 Z1343 90),Z4885,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2086,(R Z5446 u22 22),Z2086,Z2086⟩,⟨(R u87 Z2817 87),(R Z6134 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z608,Z4116,Z7406,Z608⟩,⟨Z1503,Z5008,Z1503,Z1503⟩,⟨(R u43 Z2252 43),(R Z5679 u127 127),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2993 u124 124),Z6376,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,Z6664,(R u1 Z44 1)⟩,⟨(R Z962 u23 23),Z4600,Z7837,(R Z962 u23 23)⟩,⟨Z1784,Z5269,Z1784,Z1784⟩,⟨(R u113 Z2519 113),(R Z5785 u127 127),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3637,Z6858,(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1192 87),(R Z4792 u84 84),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2000,(R Z5371 u84 84),Z2000,Z2000⟩,⟨(R u49 Z2688 49),(R Z5860 u124 124),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z459,Z3848,(R Z7321 u16 16),Z459⟩,⟨Z1384,(R Z4901 u124 124),Z1384,Z1384⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5469 u22 22),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2850,Z6204,Z2850,Z2850⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4252 u127 127),(R Z7513 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5027,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2315 109),(R (R Z5706 u124 124) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3137 109),Z6424,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3463,(R Z6767 u16 16),(R u1 Z102 1)⟩,⟨Z1001,Z4660,Z1001,Z1001⟩,⟨Z1859,(R Z5289 u124 124),Z1859,Z1859⟩,⟨(R u113 Z2551 113),(R Z5806 u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z328,Z3688,(R Z7060 u16 16),Z328⟩,⟨(R (R Z1224 u22 22) u23 23),Z4845,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2049,(R (R Z5387 u84 84) u124 124),Z2049,Z2049⟩,⟨(R Z2757 u22 22),Z5964,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3976,(R Z7343 u16 16),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1408,(R Z4942 u84 84),Z1408,Z1408⟩,⟨(R u43 Z2210 43),(R Z5489 u22 22),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2876,(R (R Z6258 u16 16) u94 94),Z2876,Z2876⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4304 u84 84) u124 124),Z7608,(R Z749 u16 16)⟩,⟨(R u87 Z1603 87),(R Z5048 u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2334 45),(R Z5731 u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3206 u94 94) u128 128),Z6464,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3519,Z6788,Z159⟩,⟨(R u87 Z1071 87),Z4716,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1885,Z5308,Z1885,Z1885⟩,⟨(R u49 Z2591 49),Z5824,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z372,Z3741,(R Z7143 u94 94),Z372⟩,⟨(R Z1278 u26 26),Z4868,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2065,(R (R Z5405 u84 84) u124 124),Z2065,Z2065⟩,⟨Z2780,Z6001,Z2780,Z2780⟩⟩,⟨⟨(R u107 Z558 107),(R Z4046 u127 127),(R (R Z7366 u16 16) u94 94),(R u107 Z558 107)⟩,⟨(R Z1434 u26 26),(R Z4962 u22 22),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2236 107),(R (R Z5505 u22 22) u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2928 113),(R Z6316 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z814 78),Z4500,Z7678,(R u78 Z814 78)⟩,⟨(R u64 Z1640 64),(R Z5203 u84 84),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5752 u127 127),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u64 Z3272 64),(R Z6534 u94 94),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R Z6596 u94 94),(R u65 Z25 65)⟩,⟨(R (R Z905 u22 22) u26 26),Z4564,(R Z7782 u94 94),(R (R Z905 u22 22) u26 26)⟩,⟨Z1754,Z5256,Z1754,Z1754⟩,⟨(R u49 Z2505 49),Z5772,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3585,Z6843,(R u1 Z213 1)⟩,⟨(R u87 Z1180 87),Z4778,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u70 Z1973 70),(R Z5356 u84 84),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2653,Z5848,Z2653,Z2653⟩⟩,⟨⟨Z396,Z3817,(R Z7302 u16 16),Z396⟩,⟨(R u90 Z1353 90),Z4889,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2091,(R (R Z5451 u22 22) u124 124),Z2091,Z2091⟩,⟨(R u87 Z2832 87),Z6148,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z612,Z4212,(R Z7444 u94 94),Z612⟩,⟨Z1507,Z5012,Z1507,Z1507⟩,⟨(R u107 Z2273 107),Z5689,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3041 107),Z6392,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3415,Z6692,(R u65 Z64 65)⟩,⟨(R Z986 u84 84),(R Z4612 u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u43 Z1802 43),Z5273,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2523 49),Z5789,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3653,Z6869,(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1196 87),(R (R Z4796 u84 84) u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2020,(R Z5375 u84 84),Z2020,Z2020⟩,⟨(R u113 Z2712 113),Z5864,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3861,(R Z7327 u16 16),(R Z483 u26 26)⟩,⟨Z1391,(R Z4922 u22 22),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5476 u22 22),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u64 Z2854 64),Z6220,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4278 u84 84),(R Z7531 u94 94),(R u109 Z660 109)⟩,⟨Z1576,(R Z5033 u124 124),Z1576,Z1576⟩,⟨(R u109 Z2320 109),Z5710,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3151 109),Z6432,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,(R Z6771 u16 16),(R u65 Z117 65)⟩,⟨Z1005,(R Z4672 u127 127),Z1005,Z1005⟩,⟨Z1869,(R Z5295 u124 124),Z1869,Z1869⟩,⟨(R u113 Z2555 113),(R Z5810 u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3708,(R Z7073 u94 94),(R u87 Z336 87)⟩,⟨(R u87 Z1230 87),Z4854,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2053,(R Z5392 u84 84),Z2053,Z2053⟩,⟨Z2762,Z5976,Z2762,Z2762⟩⟩,⟨⟨Z512,Z4010,(R Z7348 u16 16),Z512⟩,⟨Z1412,(R Z4946 u84 84),Z1412,Z1412⟩,⟨(R u43 Z2218 43),(R (R Z5493 u22 22) u127 127),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2885,(R Z6274 u16 16),Z2885,Z2885⟩⟩,⟨⟨Z772,(R Z4350 u22 22),Z7648,Z772⟩,⟨(R u87 Z1612 87),Z5052,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2357 109),(R Z5737 u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3210 u94 94) u128 128),Z6476,(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z164,Z3525,Z6800,Z164⟩,⟨Z1093,(R Z4724 u124 124),Z1093,Z1093⟩,⟨Z1889,(R Z5312 u127 127),Z1889,Z1889⟩,⟨(R u113 Z2605 113),Z5828,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3760,(R Z7183 u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u90 Z1284 90),Z4872,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2069,(R (R Z5409 u84 84) u124 124),Z2069,Z2069⟩,⟨Z2784,Z6008,Z2784,Z2784⟩⟩,⟨⟨Z579,(R Z4060 u84 84),(R Z7378 u16 16),Z579⟩,⟨(R u90 Z1442 90),Z4991,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2240 107),Z5653,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2942,Z6332,Z2942,Z2942⟩⟩,⟨⟨(R u78 Z818 78),Z4520,Z7708,(R u78 Z818 78)⟩,⟨Z1659,(R (R Z5207 u84 84) u127 127),Z1659,Z1659⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5756,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u64 Z3276 64),Z6546,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3281 64),Z6564,(R u1 Z7 1)⟩,⟨Z828,Z4540,(R Z7737 u94 94),Z828⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5216 u22 22),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R Z2482 u128 128),Z5761,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z176,Z3551,Z6819,Z176⟩,⟨(R u70 Z1131 70),(R Z4736 u22 22),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1939,(R (R Z5319 u22 22) u84 84),Z1939,Z1939⟩,⟨(R u113 Z2617 113),(R Z5834 u127 127),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u70 Z383 70),Z3769,(R Z7258 u94 94),(R u70 Z383 70)⟩,⟨Z1296,Z4878,Z1296,Z1296⟩,⟨Z2077,(R (R Z5414 u84 84) u127 127),Z2077,Z2077⟩,⟨Z2801,(R Z6108 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R Z591 u16 16),Z4096,(R Z7388 u16 16),(R Z591 u16 16)⟩,⟨Z1467,(R Z5001 u127 127),Z1467,Z1467⟩,⟨(R u43 Z2245 43),(R Z5662 u127 127),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2972 u26 26),Z6352,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,Z6620,(R u65 Z32 65)⟩,⟨(R u90 Z927 90),(R Z4578 u124 124),(R Z7788 u94 94),(R u90 Z927 90)⟩,⟨Z1772,Z5262,Z1772,Z1772⟩,⟨(R u113 Z2510 113),(R Z5778 u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3604,(R Z6849 u94 94),(R u65 Z231 65)⟩,⟨(R u87 Z1185 87),(R Z4783 u127 127),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u70 Z1985 70),(R Z5363 u84 84),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R (R Z2676 u84 84) u124 124),Z5853,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3823,(R (R Z7311 u16 16) u94 94),(R u1 Z414 1)⟩,⟨(R (R u90 Z1359 90) u94 94),Z4894,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2096,(R (R Z5461 u22 22) u124 124),Z2096,Z2096⟩,⟨Z2843,Z6176,Z2843,Z2843⟩⟩,⟨⟨Z617,Z4228,(R Z7456 u94 94),Z617⟩,⟨(R Z1516 u94 94),(R Z5018 u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2299 45),(R Z5699 u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3067,Z6410,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,Z6742,(R u65 Z69 65)⟩,⟨Z994,Z4636,Z994,Z994⟩,⟨Z1833,Z5281,Z1833,Z1833⟩,⟨(R u49 Z2528 49),(R Z5795 u127 127),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3672,(R Z7044 u94 94),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1201,(R Z4807 u22 22),Z1201,Z1201⟩,⟨Z2032,(R Z5380 u84 84),Z2032,Z2032⟩,⟨(R u113 Z2720 113),(R Z5869 u124 124),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3868,(R Z7335 u16 16),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1397,Z4933,Z1397,Z1397⟩,⟨Z2177,(R Z5481 u22 22),Z2177,Z2177⟩,⟨Z2859,(R Z6244 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z4288 u84 84),(R Z7536 u94 94),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1585,(R Z5041 u127 127),Z1585,Z1585⟩,⟨(R u109 Z2325 109),(R Z5716 u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3171 64),Z6442,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3496,(R Z6776 u16 16),(R u65 Z128 65)⟩,⟨Z1042,(R Z4690 u127 127),Z1042,Z1042⟩,⟨Z1877,Z5301,Z1877,Z1877⟩,⟨Z2575,(R Z5816 u127 127),Z2575,Z2575⟩⟩,⟨⟨(R u87 Z345 87),Z3719,(R Z7128 u94 94),(R u87 Z345 87)⟩,⟨Z1241,Z4861,Z1241,Z1241⟩,⟨Z2058,(R Z5398 u84 84),Z2058,Z2058⟩,⟨Z2772,Z5989,Z2772,Z2772⟩⟩,⟨⟨(R u107 Z542 107),Z4032,(R Z7357 u16 16),(R u107 Z542 107)⟩,⟨Z1421,(R (R Z4951 u84 84) u127 127),Z1421,Z1421⟩,⟨(R u107 Z2227 107),(R (R Z5498 u22 22) u127 127),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2891 u128 128),Z6296,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z4359 u22 22) u124 124),(R Z7655 u94 94),(R u78 Z804 78)⟩,⟨Z1627,(R (R Z5193 u22 22) u84 84),Z1627,Z1627⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5745,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 Z3265 64),(R Z6500 u94 94),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3290 64),(R Z6580 u94 94),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4550 u127 127),(R Z7772 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5221 u22 22) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2486 u128 128),(R Z5765 u124 124),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R Z190 u84 84),Z3559,Z6829,(R Z190 u84 84)⟩,⟨(R u70 Z1140 70),Z4747,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1960,(R (R Z5323 u22 22) u84 84),Z1960,Z1960⟩,⟨Z2646,(R Z5840 u124 124),Z2646,Z2646⟩⟩,⟨⟨Z388,Z3795,(R Z7293 u16 16),Z388⟩,⟨(R u90 Z1337 90),(R Z4882 u127 127),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2083,(R Z5443 u22 22),Z2083,Z2083⟩,⟨(R Z2811 u23 23),Z6120,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z602,(R Z4110 u124 124),Z7399,Z602⟩,⟨Z1475,Z5005,Z1475,Z1475⟩,⟨(R u43 Z2249 43),Z5676,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2989,(R Z6366 u94 94),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3388,Z6648,(R u1 Z38 1)⟩,⟨(R Z958 u23 23),(R Z4588 u127 127),Z7823,(R Z958 u23 23)⟩,⟨Z1780,Z5266,Z1780,Z1780⟩,⟨(R u113 Z2515 113),(R Z5782 u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3620,(R Z6853 u94 94),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1189 87),(R Z4789 u84 84),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1990,(R Z5368 u84 84),Z1990,Z1990⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z5857 u124 124),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3843,(R Z7316 u16 16),(R u65 Z446 65)⟩,⟨Z1365,(R Z4898 u124 124),Z1365,Z1365⟩,⟨Z2100,(R Z5466 u22 22),Z2100,Z2100⟩,⟨Z2847,Z6188,Z2847,Z2847⟩⟩,⟨⟨(R u45 Z638 45),Z4240,Z7502,(R u45 Z638 45)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5024,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2312 45),Z5703,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3108 45),Z6418,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3439,(R Z6764 u16 16),(R u1 Z89 1)⟩,⟨Z998,(R Z4648 u127 127),Z998,Z998⟩,⟨Z1853,Z5286,Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R Z5801 u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z307,Z3682,(R Z7057 u16 16),Z307⟩,⟨Z1221,(R (R Z4812 u22 22) u127 127),Z1221,Z1221⟩,⟨Z2046,(R Z5384 u84 84),Z2046,Z2046⟩,⟨Z2734,Z5903,Z2734,Z2734⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3885,(R Z7339 u16 16),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1401,(R (R Z4937 u22 22) u84 84),Z1401,Z1401⟩,⟨Z2203,(R Z5486 u22 22),Z2203,Z2203⟩,⟨Z2870,(R Z6252 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R Z746 u16 16),(R Z4296 u84 84),(R Z7588 u94 94),(R Z746 u16 16)⟩,⟨Z1599,Z5045,Z1599,Z1599⟩,⟨(R u45 Z2330 45),(R Z5724 u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3178,Z6456,Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z148,Z3503,Z6783,Z148⟩,⟨(R Z1067 u22 22),Z4704,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1882,Z5305,Z1882,Z1882⟩,⟨(R u49 Z2579 49),(R Z5820 u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z359,Z3735,(R Z7140 u94 94),Z359⟩,⟨Z1254,(R Z4865 u124 124),Z1254,Z1254⟩,⟨Z2062,(R (R Z5402 u84 84) u127 127),Z2062,Z2062⟩,⟨Z2776,(R Z5994 u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u107 Z554 107),(R Z4039 u124 124),(R (R Z7363 u16 16) u94 94),(R u107 Z554 107)⟩,⟨Z1431,(R Z4959 u22 22),Z1431,Z1431⟩,⟨(R u107 Z2232 107),(R (R Z5502 u22 22) u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2902 49),Z6308,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z810,(R (R Z4368 u22 22) u127 127),Z7673,Z810⟩,⟨(R u64 Z1634 64),(R Z5199 u84 84),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2382,(R Z5749 u127 127),Z2382,Z2382⟩,⟨(R u64 Z3269 64),Z6520,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R Z6588 u94 94),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4556,(R Z7777 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1742,Z5253,Z1742,Z1742⟩,⟨(R u49 Z2495 49),Z5769,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z194,Z3578,Z6840,Z194⟩,⟨(R u87 Z1177 87),(R Z4768 u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1967 u6 6),(R Z5352 u84 84),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2650,(R Z5844 u124 124),Z2650,Z2650⟩⟩,⟨⟨(R u70 Z393 70),Z3813,(R Z7297 u16 16),(R u70 Z393 70)⟩,⟨(R u90 Z1347 90),(R Z4886 u124 124),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2087,(R Z5448 u22 22),Z2087,Z2087⟩,⟨Z2819,(R Z6136 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z609,(R Z4118 u127 127),Z7424,Z609⟩,⟨Z1504,(R Z5009 u124 124),Z1504,Z1504⟩,⟨(R u107 Z2269 107),Z5683,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3005 43),Z6380,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3399,Z6676,(R u1 Z45 1)⟩,⟨(R u87 Z979 87),Z4608,Z7843,(R u87 Z979 87)⟩,⟨(R u43 Z1789 43),Z5270,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2520 113),(R Z5786 u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u70 Z283 70),Z3639,Z6863,(R u70 Z283 70)⟩,⟨(R u87 Z1193 87),(R Z4793 u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2006,(R (R Z5372 u84 84) u127 127),Z2006,Z2006⟩,⟨(R u49 Z2694 49),(R (R Z5861 u124 124) u127 127),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z463,Z3849,(R Z7322 u16 16),Z463⟩,⟨Z1385,(R (R Z4902 u124 124) u127 127),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5470 u22 22) u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z2851 64),Z6208,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4256 u22 22) u84 84),(R Z7522 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1572,(R Z5028 u127 127),Z1572,Z1572⟩,⟨(R u109 Z2316 109),(R Z5707 u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3139 109),Z6426,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3464,(R Z6768 u16 16),(R u1 Z104 1)⟩,⟨Z1002,(R Z4664 u124 124),Z1002,Z1002⟩,⟨Z1862,Z5290,Z1862,Z1862⟩,⟨(R u113 Z2552 113),Z5807,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3691,(R Z7062 u16 16),(R u87 Z329 87)⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z4846 u124 124),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2050,(R Z5388 u84 84),Z2050,Z2050⟩,⟨(R Z2758 u22 22),(R Z5965 u16 16),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u78 Z503 78),Z3984,(R (R Z7344 u16 16) u94 94),(R u78 Z503 78)⟩,⟨Z1409,(R Z4943 u84 84),Z1409,Z1409⟩,⟨(R u43 Z2212 43),(R Z5490 u22 22),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,(R (R Z6260 u16 16) u94 94),Z2878,Z2878⟩⟩,⟨⟨Z750,(R Z4308 u84 84),(R Z7634 u94 94),Z750⟩,⟨Z1604,Z5049,Z1604,Z1604⟩,⟨(R u45 Z2335 45),Z5733,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3207 u94 94) u128 128),Z6466,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3521,Z6794,Z160⟩,⟨(R u87 Z1072 87),(R Z4718 u127 127),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1886,(R Z5309 u127 127),Z1886,Z1886⟩,⟨(R u113 Z2602 113),(R Z5825 u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z3756,(R Z7174 u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨(R Z1279 u26 26),Z4869,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2066,(R Z5406 u84 84),Z2066,Z2066⟩,⟨Z2781,Z6005,Z2781,Z2781⟩⟩,⟨⟨Z559,(R Z4047 u127 127),(R (R Z7367 u16 16) u94 94),Z559⟩,⟨(R Z1435 u26 26),(R (R Z4963 u22 22) u124 124),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2237 107),(R (R Z5506 u22 22) u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2930 113),Z6320,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u78 Z815 78),(R Z4504 u124 124),Z7679,(R u78 Z815 78)⟩,⟨(R u64 Z1643 64),(R Z5204 u84 84),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5753,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u64 Z3273 64),(R Z6536 u94 94),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,Z6604,(R u65 Z26 65)⟩,⟨(R Z906 u22 22),Z4568,(R Z7783 u94 94),(R Z906 u22 22)⟩,⟨Z1755,(R Z5257 u127 127),Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R Z5773 u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3598,Z6844,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1181 87),Z4779,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u70 Z1976 70),(R Z5359 u84 84),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2654,(R Z5849 u127 127),Z2654,Z2654⟩⟩,⟨⟨Z397,Z3818,(R Z7307 u16 16),Z397⟩,⟨(R (R u90 Z1354 90) u94 94),Z4890,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2092,(R (R Z5453 u22 22) u127 127),Z2092,Z2092⟩,⟨(R Z2834 u127 127),Z6152,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z613,Z4214,Z7448,Z613⟩,⟨Z1510,Z5013,Z1510,Z1510⟩,⟨(R u107 Z2275 107),(R Z5692 u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6396,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,Z6696,(R u65 Z65 65)⟩,⟨Z990,Z4616,Z990,Z990⟩,⟨(R u107 Z1815 107),(R Z5274 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),Z5790,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3654,Z6870,(R u78 (R u70 Z288 70) 78)⟩,⟨(R u87 Z1197 87),(R Z4797 u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2021,(R Z5376 u84 84),Z2021,Z2021⟩,⟨(R u113 Z2713 113),(R Z5865 u127 127),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3862,(R Z7329 u16 16),(R (R Z484 u14 14) u26 26)⟩,⟨Z1392,Z4926,Z1392,Z1392⟩,⟨Z2155,(R Z5477 u22 22),Z2155,Z2155⟩,⟨(R u64 Z2855 64),(R Z6234 u16 16),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4280 u84 84),(R Z7532 u94 94),(R u109 Z663 109)⟩,⟨Z1578,Z5034,Z1578,Z1578⟩,⟨(R u109 Z2321 109),Z5712,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3153 u127 127),Z6434,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,(R Z6772 u16 16),(R u65 Z118 65)⟩,⟨Z1006,Z4676,Z1006,Z1006⟩,⟨Z1870,(R Z5297 u127 127),Z1870,Z1870⟩,⟨(R u113 Z2556 113),(R Z5811 u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3710,(R Z7086 u94 94),(R u87 Z340 87)⟩,⟨(R u87 Z1231 87),(R Z4856 u124 124),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2054,(R Z5393 u84 84),Z2054,Z2054⟩,⟨Z2764,Z5978,Z2764,Z2764⟩⟩,⟨⟨(R u43 Z519 43),Z4011,(R Z7349 u16 16),(R u43 Z519 43)⟩,⟨Z1413,(R Z4947 u84 84),Z1413,Z1413⟩,⟨(R u43 Z2222 43),(R Z5494 u22 22),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2887 u128 128),(R Z6276 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z773,(R Z4352 u22 22),Z7649,Z773⟩,⟨(R u87 Z1615 87),(R Z5053 u127 127),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2358 109),Z5739,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3213 64),Z6480,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨Z165,Z3545,Z6801,Z165⟩,⟨(R u70 Z1124 70),(R (R Z4726 u124 124) u127 127),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1890,(R (R Z5315 u22 22) u84 84),Z1890,Z1890⟩,⟨(R u113 Z2612 113),(R Z5829 u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3761,(R Z7193 u94 94),(R Z378 u16 16)⟩,⟨(R u90 Z1286 90),(R Z4873 u124 124),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2072,(R Z5410 u84 84),Z2072,Z2072⟩,⟨Z2785,Z6012,Z2785,Z2785⟩⟩,⟨⟨(R Z586 u16 16),Z4080,(R Z7380 u16 16),(R Z586 u16 16)⟩,⟨Z1445,Z4992,Z1445,Z1445⟩,⟨(R u107 Z2241 107),Z5658,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,Z6336,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z819 78),Z4524,(R Z7733 u94 94),(R u78 Z819 78)⟩,⟨Z1668,(R Z5211 u22 22),Z1668,Z1668⟩,⟨Z2435,Z5757,Z2435,Z2435⟩,⟨(R u64 Z3277 64),Z6548,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36603 ok36603)
