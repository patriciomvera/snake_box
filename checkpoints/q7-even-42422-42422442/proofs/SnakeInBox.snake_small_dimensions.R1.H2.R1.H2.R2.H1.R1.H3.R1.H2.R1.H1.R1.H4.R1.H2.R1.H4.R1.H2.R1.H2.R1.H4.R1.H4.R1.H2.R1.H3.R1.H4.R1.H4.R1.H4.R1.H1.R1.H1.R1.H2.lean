import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s39465 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 1062977062656868412) (lf 57349)) (node (lf 1351813) (lf 900827140340645946) (lf 1351813) (lf 1351813)) (node (lf 46734412161093) (lf 927847088032170030) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 9445498655749859262478) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268778631) (lf 3244349) (lf 10268778631) (lf 10268778631)) (node (lf 59927477755949) (lf 8264852992934283558928) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893197963) (lf 1135043458425127032) (lf 13893197963) (lf 13893197963)) (node (lf 138554371817644) (lf 8707628904894762926116) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 7600842271574514024582) (lf 3285391) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3288719377) (lf 774702703892070424) (lf 3288719377) (lf 3288719377)) (node (lf 1728659) (lf 1062965522348212272) (lf 1728659) (lf 1728659)) (node (lf 16980582645) (lf 9445795906519405789222) (lf 16980582645) (lf 16980582645))) (node (node (lf 6715326495144419672198) (lf 105563317100568) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33539064487979) (lf 864791194616905758) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728715) (lf 7010528434717234380808) (lf 1728715) (lf 1728715)) (node (lf 114852675792889672658288700) (lf 7674728336952530599984) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597575) (lf 3440927) (lf 9445777905315035807806) (lf 1597575)) (node (lf 127005875364007) (lf 123158390112352) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302198343) (lf 9150422830154240180278) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 8707745986390446866446) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171595) (lf 3424585) (lf 1171595) (lf 1171595)) (node (lf 26941189349415) (lf 9297942718657935556624) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929432590) (lf 9298276029010826690656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8657952877) (lf 1153011673150717988) (lf 8657952877) (lf 8657952877))) (node (node (lf 97316511015049) (lf 3473785) (lf 97316511015049) (lf 97316511015049)) (node (lf 11289920815357227327522) (lf 819738700165857304) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 680007) (lf 140746078969916) (lf 680007) (lf 680007)) (node (lf 2023667) (lf 855777391849963562) (lf 2023667) (lf 2023667))) (node (node (lf 1269787) (lf 819744752982736926) (lf 1269787) (lf 1269787)) (node (lf 173726931304492) (lf 8265069173412979130398) (lf 173726931304492) (lf 173726931304492)) (node (lf 1843421) (lf 9445525674049088651272) (lf 1843421) (lf 1843421)) (node (lf 17249034487) (lf 1153019369732112434) (lf 17249034487) (lf 17249034487)))) (node (node (node (lf 1220741) (lf 3162411) (lf 9445804936808404729936) (lf 1220741)) (node (lf 127555161342088) (lf 136352529055820) (lf 127555161342088) (lf 127555161342088)) (node (lf 57730333745221) (lf 954868686601748538) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835899593) (lf 765693304271880212) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 94567664795780) (lf 3424597) (lf 94567664795780) (lf 94567664795780)) (node (lf 61027123585063) (lf 7600959357463881646096) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535523155985) (lf 1062965520469164052) (lf 44535523155985) (lf 44535523155985)) (node (lf 8657903665) (lf 8781695104366632828964) (lf 8657903665) (lf 8657903665))) (node (node (lf 1220629) (lf 878285499884830736) (lf 1220629) (lf 1220629)) (node (lf 16376021156) (lf 1116998270905679896) (lf 16376021156) (lf 16376021156)) (node (lf 1777753) (lf 1153051255569743955) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445145505848) (lf 7674728333653995716650) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 2080595983) (lf 105564660326444) (lf 2080595983) (lf 2080595983)) (node (lf 12953575611) (lf 837764093791649836) (lf 12953575611) (lf 12953575611)) (node (lf 140752589619408) (lf 7231979435594699227144) (lf 140752589619408) (lf 140752589619408)) (node (lf 70926889590881) (lf 129749620326456) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11208351879) (lf 3195187) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 6420151563962208682000) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912455598217) (lf 1117002671636545608) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846250155) (lf 1153002877057728532) (lf 16846250155) (lf 16846250155))) (node (node (lf 113809185431687) (lf 3473761) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015105904783) (lf 6346391613663047041048) (lf 105015105904783) (lf 105015105904783)) (node (lf 6510223377) (lf 950363986388828202) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867123) (lf 7231916401692590342182) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14295408773) (lf 107212048007184) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 9298167903037351002136) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 8707529810309797806088) (lf 16711950553) (lf 16711950553)) (node (lf 2072827) (lf 9445831937515448074282) (lf 2072827) (lf 2072827))) (node (node (lf 158336117047312) (lf 107215270035502) (lf 158336117047312) (lf 158336117047312)) (node (lf 12819226783) (lf 1116987273641558060) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 9445795890026731372552) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 1099009158747635768) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155655) (lf 3260687) (lf 1071986461069115452) (lf 155655)) (node (lf 1368103) (lf 1116999922454822970) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1135012670891589678) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 9002803819577788989454) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731907717) (lf 3244351) (lf 9731907717) (lf 9731907717)) (node (lf 11068532865974057410596) (lf 6715389541134645952528) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 59928820162629) (lf 8265069196502723313736) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960527) (lf 792723698397610020) (lf 7449960527) (lf 7449960527))) (node (node (lf 44531361898505) (lf 3457393) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751783085) (lf 9297933715856727310360) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762089264516544363790356) (lf 1062965522482430002) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549861) (lf 792726996932493354) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410069) (lf 900827138058944536) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 9150422816960100646942) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1663131) (lf 8707628889501600137224) (lf 1663131) (lf 1663131)) (node (lf 141304224768237) (lf 8707800048277673082928) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1597587) (lf 3178789) (lf 8781587035567761784900) (lf 1597587)) (node (lf 15637733541) (lf 138551552901244) (lf 15637733541) (lf 15637733541)) (node (lf 15503794375) (lf 927847088569040950) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 9002947934765865107470) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403045515) (lf 3391821) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994343) (lf 9297978747454954586128) (lf 34637904994343) (lf 34637904994343)) (node (lf 113813078204559) (lf 116007604027400) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449944145) (lf 1044925280483246116) (lf 7449944145) (lf 7449944145))) (node (node (lf 14026940553) (lf 3219847) (lf 14026940553) (lf 14026940553)) (node (lf 12550856883) (lf 864793393237540888) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038938879508502) (lf 1062953972912513086) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577781943) (lf 1153014971685601322) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269907) (lf 107215269904414) (lf 1269907) (lf 1269907)) (node (lf 173731159187500) (lf 9298167906335885885470) (lf 173731159187500) (lf 173731159187500)) (node (lf 794719) (lf 936823494652919816) (lf 794719) (lf 794719)) (node (lf 17249001663) (lf 9445588747533616136242) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 13221666949) (lf 3309867) (lf 9445795942803289505896) (lf 13221666949)) (node (lf 58827831877675) (lf 1117005970372755534) (lf 58827831877675) (lf 58827831877675)) (node (lf 99135754527527676485877828) (lf 8265042167208377647162) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117020816129425608) (lf 8781415872393642328084) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 43433863553039) (lf 3359063) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015240155307) (lf 927820693310636048) (lf 105015240155307) (lf 105015240155307)) (node (lf 6510223439) (lf 116009483075620) (lf 6510223439) (lf 6510223439)) (node (lf 13577299093589848621104) (lf 9003074047650059616292) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1243039678052057092) (lf 878297594512916496) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1499191) (lf 9150485864056349065240) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 639585917903945736) (lf 5973385241) (lf 5973385241)) (node (lf 136905641238745) (lf 8707800044979138199594) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 105014032031887) (lf 94568939356204) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691307167) (lf 105564659613740) (lf 106115691307167) (lf 106115691307167)) (node (lf 876647) (lf 7674728314962298044424) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 1062953972912341048) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7305658333200028598407) (lf 3408183) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 684626313297985552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035209) (lf 123158187999308) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742765) (lf 8707800032884510294036) (lf 7315742765) (lf 7315742765))) (node (node (lf 96217938911371) (lf 3162467) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458746023) (lf 7379409281792660979736) (lf 131404458746023) (lf 131404458746023)) (node (lf 123709085524113) (lf 1044951123436044330) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727597867093) (lf 1062940778772758566) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691192343) (lf 1008885487811190800) (lf 3691192343) (lf 3691192343)) (node (lf 1107989974220161174) (lf 6862963501421172195358) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711884953) (lf 7231862342004387381256) (lf 16711884953) (lf 16711884953)) (node (lf 2056435) (lf 1098975073886732336) (lf 2056435) (lf 2056435))) (node (node (lf 417827) (lf 1008901984982138926) (lf 417827) (lf 417827)) (node (lf 140750441922736) (lf 9150539918246993887276) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990851) (lf 6272631653468280750094) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 1098982770468175932) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 1153052355081388092) (lf 1106053)) (node (lf 10847144912192639614982) (lf 12886237260) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111478853765) (lf 9150512897748741242926) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 882783596854083598) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268844169) (lf 3178821) (lf 10268844169) (lf 10268844169)) (node (lf 130303739125925) (lf 7822194185559232315408) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124497688531386436) (lf 1008922871206674508) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13503516619794991923246) (lf 8560081973902582349860) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 3195253) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783057) (lf 783709903146827800) (lf 106114751783057) (lf 106114751783057)) (node (lf 134704738771141) (lf 116011630624828) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 8560081977201117233194) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252196339615170568) (lf 954870333587488792) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015911211163) (lf 954868684722700318) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 792708304966385672) (lf 6510321749) (lf 6510321749)) (node (lf 141304224653533) (lf 8707908134668730171440) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 9003074065242245660740) (lf 2483101701)) (node (lf 11879620745) (lf 1008916280780783688) (lf 11879620745) (lf 11879620745)) (node (lf 8486430125394151096454) (lf 1008906378532192310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 9003074035555431710734) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3359055) (lf 13624500363) (lf 13624500363)) (node (lf 61026184060943) (lf 900825488254631952) (lf 61026184060943) (lf 61026184060943)) (node (lf 936862535504150670) (lf 1062965519663857672) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449747505) (lf 8707718976887310499876) (lf 7449747505) (lf 7449747505))) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 16308986035) (lf 8264979098121896673304) (lf 16308986035) (lf 16308986035)) (node (lf 1777815) (lf 1062965524495695952) (lf 1777815) (lf 1777815)) (node (lf 70926621122665) (lf 1044928579018129450) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10671579275) (lf 954870333990141982) (lf 10671579275) (lf 10671579275)) (node (lf 34638576082975) (lf 864786797509853228) (lf 34638576082975) (lf 34638576082975)) (node (lf 8657838161) (lf 855758700152324104) (lf 8657838161) (lf 8657838161)) (node (lf 16577847487) (lf 8781587025672157134898) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 2617319431) (lf 3522861) (lf 9003083094431732973676) (lf 2617319431)) (node (lf 90068884532267570048622626) (lf 1135023667417153620) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 114912455614661) (lf 8265096210403906191418) (lf 114912455614661) (lf 114912455614661)) (node (lf 7181262891) (lf 8707655917696434176020) (lf 7181262891) (lf 7181262891))) (node (node (lf 81605370723245044590043146) (lf 3490135) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 97318524477583) (lf 8265069165716397735952) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448841) (lf 950352991003951142) (lf 5436448841) (lf 5436448841)) (node (lf 1990771) (lf 6494019617145101828134) (lf 1990771) (lf 1990771))) (node (node (lf 1220755) (lf 878304191582781456) (lf 1220755) (lf 1220755)) (node (lf 31339772698647) (lf 1008889885857775640) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901705) (lf 8559928836122088685576) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410315284696) (lf 8707908131370195288106) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 104464276209806) (lf 1008900885470511148) (lf 104464276209806) (lf 104464276209806)) (node (lf 105015911309471) (lf 1116998272247857196) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892581) (lf 8560226073697495678984) (lf 1892581) (lf 1892581)) (node (lf 17248821441) (lf 1062963868517138488) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 79791760533807327459983364) (lf 3211577) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 9297843639466133225488) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262138234951729288) (lf 1008919579114340430) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8389500973) (lf 747687702123823140) (lf 8389500973) (lf 8389500973))) (node (node (lf 113810124955783) (lf 3309923) (lf 113810124955783) (lf 113810124955783)) (node (lf 8781505959783715651750) (lf 8264852997332330070040) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229322158224) (lf 1071972721200316458) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13724936101522781798484) (lf 1071947978161750054) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10671562903) (lf 1134986279256612880) (lf 10671562903) (lf 10671562903)) (node (lf 171527639580696) (lf 7822194193255813709854) (lf 171527639580696) (lf 171527639580696)) (node (lf 1007709) (lf 6272640657369000624136) (lf 1007709) (lf 1007709)) (node (lf 16846250171) (lf 936845484885508144) (lf 16846250171) (lf 16846250171))) (node (node (lf 1466531) (lf 878304194132918326) (lf 1466531) (lf 1466531)) (node (lf 17181450416) (lf 9298276000423524368428) (lf 17181450416) (lf 17181450416)) (node (lf 1876069) (lf 747675607495917582) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 1062957271447273532) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 8707746012778725933118) (lf 1597573)) (node (lf 15503581351) (lf 116561320345684) (lf 15503581351) (lf 15503581351)) (node (lf 1026930679425286276) (lf 9298167915131978907694) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 1071934784022216718) (lf 1892455) (lf 1892455))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906250925) (lf 864786795630805008) (lf 15906250925) (lf 15906250925)) (node (lf 61028331806735) (lf 9150593980134220103758) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040911023) (lf 90163980468260) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389090457605750792) (lf 3375481) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953460881) (lf 9297942723055982067736) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834406036) (lf 129749620514876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130803) (lf 8560090984400371990570) (lf 16712130803) (lf 16712130803))) (node (node (lf 118757524684948) (lf 1135014318682636312) (lf 118757524684948) (lf 118757524684948)) (node (lf 1126004372998078618) (lf 8265042151815214858270) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369941) (lf 8560081958509419560968) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606975708) (lf 9003074054247129382960) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 9445777915210640457808) (lf 4630814725)) (node (lf 96768164659336) (lf 116559171977292) (lf 96768164659336) (lf 96768164659336)) (node (lf 40136939708425) (lf 9298167919530025418806) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004680) (lf 738671706776043540) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1187973) (lf 3490127) (lf 1187973) (lf 1187973)) (node (lf 34637770743823) (lf 1008911879311720464) (lf 34637770743823) (lf 34637770743823)) (node (lf 1712209) (lf 950356287928270862) (lf 1712209) (lf 1712209)) (node (lf 8657936465) (lf 8560226089090658467876) (lf 8657936465) (lf 8657936465))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 16443138213) (lf 105563317436440) (lf 16443138213) (lf 16443138213)) (node (lf 2023623) (lf 1071984268823871592) (lf 2023623) (lf 2023623)) (node (lf 113643749955258445950943320) (lf 1153014971685634090) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1269909) (lf 1134996726899245086) (lf 1269909) (lf 1269909)) (node (lf 1432179319744348190) (lf 8264961094718503436332) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1153045214430691536) (lf 1062924286098374664) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 140753999085758) (lf 104457765879864) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 10134560903) (lf 3211569) (lf 10134560903) (lf 10134560903)) (node (lf 102816082665643) (lf 1135030264486920288) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455614601) (lf 109964048302152) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726059) (lf 936830091722719252) (lf 15906726059) (lf 15906726059))) (node (node (lf 96216999387275) (lf 3318163) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221903) (lf 9298113855443775946768) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448785) (lf 950356289807319082) (lf 5436448785) (lf 5436448785)) (node (lf 16577880243) (lf 7231889380094826070054) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295441557) (lf 107215269789712) (lf 14295441557) (lf 14295441557)) (node (lf 93696104703966975552176150) (lf 8265096191712208519192) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564368585) (lf 6272559592575707807752) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 8781713122063677227050) (lf 2056315) (lf 2056315))) (node (node (lf 6509813785) (lf 1135001675037114412) (lf 6509813785) (lf 6509813785)) (node (lf 12819325087) (lf 9150485875051465343020) (lf 12819325087) (lf 12819325087)) (node (lf 1876131) (lf 9445669789237164769288) (lf 1876131) (lf 1876131)) (node (lf 141303956119745) (lf 1153049056546455608) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 9740205143287027277828) (lf 3391803) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59926403964965) (lf 6862900443329807499280) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302231115) (lf 1117009268706312276) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590573) (lf 7010528450110397169700) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7600770206283894702214) (lf 3260777) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959233624260750) (lf 6715389545532692463640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 680003) (lf 116010288349232) (lf 680003) (lf 680003)) (node (lf 139104664576213) (lf 8781695105466144456742) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159251) (lf 878296495538143256) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 864786796570329118) (lf 1531963) (lf 1531963)) (node (lf 1810643) (lf 8707610875103090622472) (lf 1810643) (lf 1810643)) (node (lf 70926889492541) (lf 1098975073886765104) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10773348923200854310916) (lf 954870335600754742) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 864793394713935918) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 765690005736996878) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 1062963868517138492) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3457291) (lf 1071984262045827132) (lf 90117)) (node (lf 1876133) (lf 107214866579514) (lf 1876133) (lf 1876133)) (node (lf 55530505183301) (lf 954868685796442158) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778560549) (lf 792711603769704462) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370119) (lf 3277117) (lf 110511187370119) (lf 110511187370119)) (node (lf 59927477723173) (lf 9150296708473952649232) (lf 59927477723173) (lf 59927477723173)) (node (lf 1053955576127045770) (lf 927851479636213832) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135037413930598572) (lf 9002776810074652622884) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1187857) (lf 3375473) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 7822194189957278826520) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 1071972721602969648) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 9445804913718660546598) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253401) (lf 105564056256536) (lf 1253401) (lf 1253401)) (node (lf 33539064487963) (lf 8264961087021922041886) (lf 33539064487963) (lf 33539064487963)) (node (lf 2056403) (lf 7231889363602151653384) (lf 2056403) (lf 2056403)) (node (lf 114852675792889672121417788) (lf 8560172052492199690288) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1204363) (lf 3473695) (lf 9003074061943710777406) (lf 1204363)) (node (lf 8486322024707295297670) (lf 136352328081528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6912794631) (lf 9297996782744185028662) (lf 6912794631) (lf 6912794631)) (node (lf 6912794663) (lf 8560226076996030562318) (lf 6912794663) (lf 6912794663))) (node (node (lf 1269899) (lf 3457353) (lf 1269899) (lf 1269899)) (node (lf 34637904994347) (lf 864791193677381648) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405666967755) (lf 116009886015530) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449976913) (lf 855774093315112996) (lf 7449976913) (lf 7449976913))) (node (node (lf 114908697059465) (lf 3506553) (lf 114908697059465) (lf 114908697059465)) (node (lf 11289920813158002606098) (lf 7822239225953552613400) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 974931) (lf 140751649374268) (lf 974931) (lf 974931)) (node (lf 16577880247) (lf 1044928579018096682) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959676955) (lf 878301993499017246) (lf 3959676955) (lf 3959676955)) (node (lf 1423205656064114732) (lf 9150512888952648220702) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 16980353237) (lf 801715504489578504) (lf 16980353237) (lf 16980353237)) (node (lf 17249034479) (lf 1062947375842558002) (lf 17249034479) (lf 17249034479)))) (node (node (node (lf 1351813) (lf 3195179) (lf 9445831958406169002064) (lf 1351813)) (node (lf 127555161325704) (lf 138551552344140) (lf 127555161325704) (lf 127555161325704)) (node (lf 48933166948361) (lf 1008911882130292794) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712016101) (lf 765693304540315668) (lf 16712016101) (lf 16712016101))) (node (node (lf 1171471) (lf 3473749) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 7822320286348798918672) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412361) (lf 1153002877057916948) (lf 53331750412361) (lf 53331750412361)) (node (lf 7047094321) (lf 9003056033251550101540) (lf 7047094321) (lf 7047094321))) (node (node (lf 46730922074131) (lf 711647910458277904) (lf 46730922074131) (lf 46730922074131)) (node (lf 16376021140) (lf 1135012669415194648) (lf 16376021140) (lf 16376021140)) (node (lf 6510288981) (lf 1153051261139943532) (lf 6510288981) (lf 6510288981)) (node (lf 113643749955257345633878072) (lf 8560172049193664806954) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 4228112411) (lf 105564659540012) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372719) (lf 8264979109117012951084) (lf 106115691372719) (lf 106115691372719)) (node (lf 843877) (lf 7674701293364533772296) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 130849266171960) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355835527) (lf 3227955) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 6715299469142098378768) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107668906181) (lf 1135017070146060360) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 7674728321559367811092) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938927759) (lf 3490145) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458746027) (lf 6420178589958019465240) (lf 131404458746027) (lf 131404458746027)) (node (lf 123709085573321) (lf 950367284923760682) (lf 123709085573321) (lf 123709085573321)) (node (lf 66528306159701) (lf 7674638259462424887334) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1745045) (lf 927848735286345744) (lf 1745045) (lf 1745045)) (node (lf 135802505322663) (lf 9298275989428408090648) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272217) (lf 6272631650169745866760) (lf 15101272217) (lf 15101272217)) (node (lf 16980599027) (lf 801737494722134064) (lf 16980599027) (lf 16980599027))) (node (node (lf 303139) (lf 900827139535339566) (lf 303139) (lf 303139)) (node (lf 7084410014100092207262) (lf 1135001672419475500) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1990891) (lf 9445804897225986129928) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 1153052355081388088) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155659) (lf 3293455) (lf 1099008059235991612) (lf 155659)) (node (lf 10846928735012479320070) (lf 1135014320964337722) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115941660810297348) (lf 8265042160611307880494) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 9445525677347623534606) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268778629) (lf 3277119) (lf 10268778629) (lf 10268778629)) (node (lf 11879686315) (lf 864785696119160848) (lf 11879686315) (lf 11879686315)) (node (lf 59929625468997) (lf 8265096218100487585864) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960495) (lf 7010555471708161441828) (lf 7449960495) (lf 7449960495))) (node (node (lf 3288473615) (lf 3482023) (lf 3288473615) (lf 3288473615)) (node (lf 97318524526737) (lf 6862972505321892069400) (lf 97318524526737) (lf 97318524526737)) (node (lf 102762974726248130400632852) (lf 1071972721737187378) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549845) (lf 7010555475006696325162) (lf 16980549845) (lf 16980549845))) (node (node (lf 31337759285257) (lf 89620398833688) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911276715) (lf 900825489194156062) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056347) (lf 9002776794681489833992) (lf 2056347) (lf 2056347)) (node (lf 139105067245805) (lf 8781587024572645507120) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 9445669822222513602628) (lf 7158066364012550996100)) (node (lf 11879637129) (lf 109964249628744) (lf 11879637129) (lf 11879637129)) (node (lf 13490512007) (lf 954868686333313078) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 9445669792535699652622) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3440973) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 864793392700669968) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532717199) (lf 936823494854443016) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449944113) (lf 1062939679261163556) (lf 7449944113) (lf 7449944113))) (node (node (lf 14027202705) (lf 3375485) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 7379535382582227583000) (lf 12282388627) (lf 12282388627)) (node (lf 1777875) (lf 1153025966802100286) (lf 1777875) (lf 1777875)) (node (lf 2039929) (lf 855777391849996330) (lf 2039929) (lf 2039929))) (node (node (lf 1269899) (lf 900827138461597726) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 9298275992726942973982) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 1062924286098341896) (lf 778319) (lf 778319)) (node (lf 17248936127) (lf 8560172053591711318066) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 13221798021) (lf 3375405) (lf 9003083092232709718120) (lf 13221798021)) (node (lf 32438747488267) (lf 1135020368882270286) (lf 32438747488267) (lf 32438747488267)) (node (lf 99135164195684672269221896) (lf 9150485882748046737466) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925227) (lf 792714902036152340) (lf 1925227) (lf 1925227))) (node (node (lf 43433863667727) (lf 3408215) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510351) (lf 954842291477512208) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412305) (lf 950373881590972452) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380159482921353264) (lf 9445795905419894161444) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 1243039678253408260) (lf 819734301515366416) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 34638441930803) (lf 9298059816646293913624) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510288969) (lf 7010402333927667777544) (lf 6510288969) (lf 6510288969)) (node (lf 141303956185305) (lf 8781587021274110623786) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 105014031999119) (lf 107213927055404) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575599) (lf 927847087897952300) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 8560172030501967134728) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 936856480001851448) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 8633913990596238000266) (lf 7822104113566684741648) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769540) (lf 136352327729228) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693645) (lf 9445777882225291624468) (lf 7315693645) (lf 7315693645))) (node (node (lf 113810124955787) (lf 3195235) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403384938639) (lf 711652309108768792) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159329751240) (lf 1062942977796235306) (lf 123159329751240) (lf 123159329751240)) (node (lf 66528306045013) (lf 936839987327369254) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3691241495) (lf 1008913528579162128) (lf 3691241495) (lf 3691241495)) (node (lf 1107986125593821334) (lf 864785697058684958) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9150593986187708924056) (lf 7674584199774221926408) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2056427) (lf 1153018270220484656) (lf 2056427) (lf 2056427))) (node (node (lf 1351843) (lf 1008913530592428078) (lf 1351843) (lf 1351843)) (node (lf 17181450430) (lf 9298113870836938735660) (lf 17181450430) (lf 17181450430)) (node (lf 1990819) (lf 738668408241160206) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 1153025966801928252) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 1153055653616320572) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 13087801420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907571875973) (lf 8265096203806836424750) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547845) (lf 936826793187835918) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187435657) (lf 3195205) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906218155) (lf 8264916043329066860560) (lf 15906218155) (lf 15906218155)) (node (lf 12249124504285802504266) (lf 1117009263874179148) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040943823) (lf 8707655926492527198244) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957257) (lf 3277173) (lf 5435957257) (lf 5435957257)) (node (lf 12953460909) (lf 7600842268271616311320) (lf 12953460909) (lf 12953460909)) (node (lf 134704470204565) (lf 116012436029500) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147507) (lf 8707655929791062081578) (lf 8121147507) (lf 8121147507))) (node (node (lf 84122774184073) (lf 1008895936929988632) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001528610987) (lf 1008911880251244574) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321741) (lf 792708305234821128) (lf 6510321741) (lf 6510321741)) (node (lf 139104664527069) (lf 8781695110963702595632) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 9445795923012080205892) (lf 4630585349)) (node (lf 15637815461) (lf 1117002671837872200) (lf 15637815461) (lf 15637815461)) (node (lf 1646665) (lf 1135007169977614390) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 9445795893325266255886) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187979) (lf 3408207) (lf 1187979) (lf 1187979)) (node (lf 34637770743847) (lf 105562780565520) (lf 34637770743847) (lf 34637770743847)) (node (lf 1071971074416656526) (lf 1071972718918615048) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8657936489) (lf 7674728330355460833316) (lf 8657936489) (lf 8657936489))) (node (node (lf 3422724115) (lf 3473789) (lf 3422724115) (lf 3422724115)) (node (lf 16308920467) (lf 9150422813661565763608) (lf 16308920467) (lf 16308920467)) (node (lf 1728711) (lf 1153037517043269712) (lf 1728711) (lf 1728711)) (node (lf 70926621122617) (lf 1062942977796046890) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12550660251) (lf 1008895937332641822) (lf 12550660251) (lf 12550660251)) (node (lf 34638307647519) (lf 8264925065921484406828) (lf 34638307647519) (lf 34638307647519)) (node (lf 106390194929471084095537232) (lf 882780298319200264) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 140754267586798) (lf 9445669812326908952626) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 9445804952201567518828) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 1117015863829921888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 9150593969139103825978) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 81367887446036) (lf 16040960235) (lf 16040960235))) (node (node (lf 81605370723245044590043142) (lf 3359067) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403519221927) (lf 9150512881256066826256) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388905489) (lf 950356289538883622) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852679219) (lf 6567806593440074252326) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295408787) (lf 105562780229648) (lf 14295408787) (lf 14295408787)) (node (lf 65424767508519) (lf 1134990677303197720) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973286937) (lf 8707502788712033533960) (lf 5973286937) (lf 5973286937)) (node (lf 1121531563521933528) (lf 8781695107665167712298) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 104464276177038) (lf 1008913530458210348) (lf 104464276177038) (lf 104464276177038)) (node (lf 12819325111) (lf 1135012670757371948) (lf 12819325111) (lf 12819325111)) (node (lf 1925349) (lf 8707800026287440527368) (lf 1925349) (lf 1925349)) (node (lf 141304224751841) (lf 1153035862406725688) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 9740205138888510980100) (lf 3277113) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538393350187) (lf 6346391609265000529936) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443769480) (lf 1117005970171428942) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315497005) (lf 6494019616045590200356) (lf 7315497005) (lf 7315497005))) (node (node (lf 113811198697607) (lf 3342691) (lf 113811198697607) (lf 113811198697607)) (node (lf 8781442908838841073806) (lf 9150296712871999160344) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123159329702032) (lf 1098994318964588586) (lf 123159329702032) (lf 123159329702032)) (node (lf 13724936103172250566740) (lf 1153012772662378534) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10268893319) (lf 1135014318145765392) (lf 10268893319) (lf 10268893319)) (node (lf 171531867463734) (lf 8264916051025648255006) (lf 171531867463734) (lf 171531867463734)) (node (lf 1007691) (lf 6494001586253917896712) (lf 1007691) (lf 1007691)) (node (lf 2072701) (lf 1044931877553012784) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 107215270101046) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 6863008546213539004462) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 7674593210272011567118) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 1071964470836232252) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3522841) (lf 8560226103384309628990) (lf 1138823)) (node (lf 12282290311) (lf 123158187999267) (lf 12282290311) (lf 12282290311)) (node (lf 8412670170696942895236) (lf 9298276001523035996206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 1152999578522845198) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 3293511) (lf 1138699) (lf 1138699)) (node (lf 15906218149) (lf 7822203192758487072784) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644900102929465414) (lf 9150593983432754987092) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040714415) (lf 1044925280483213348) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956873) (lf 3408249) (lf 9731956873) (lf 9731956873)) (node (lf 864788446912544912) (lf 6863008534118911098904) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002017000365523092) (lf 129756532932668) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2040055) (lf 8707664936990316838954) (lf 2040055) (lf 2040055))) (node (node (lf 972861642219094152) (lf 774708756708950046) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126004372998013082) (lf 954849988058906654) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8389369933) (lf 8707655911099364409352) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609606910172) (lf 9445795912016963928112) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1122437) (lf 3260711) (lf 8781713142954398154832) (lf 1122437)) (node (lf 127555161342116) (lf 116561319460940) (lf 127555161342116) (lf 127555161342116)) (node (lf 57729259986953) (lf 900825491073204282) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 8781388850795878055956) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11611021445) (lf 3539279) (lf 11611021445) (lf 11611021445)) (node (lf 61027123585067) (lf 1116998270368808976) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535523156041) (lf 116008006680590) (lf 44535523156041) (lf 44535523156041)) (node (lf 8657936433) (lf 8707800041680603316260) (lf 8657936433) (lf 8657936433))) (node (node (lf 12013723795) (lf 89619861889040) (lf 12013723795) (lf 12013723795)) (node (lf 16443138197) (lf 927847086555775000) (lf 16443138197) (lf 16443138197)) (node (lf 1630359) (lf 1099005866588143720) (lf 1630359) (lf 1630359)) (node (lf 113643749955258445950943288) (lf 8707718980185845383210) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1810581) (lf 1135014319085289502) (lf 1810581) (lf 1810581)) (node (lf 106115691405495) (lf 9150404810258172526636) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709823844560) (lf 1071931485487333384) (lf 123709823844560) (lf 123709823844560)) (node (lf 137455464202430) (lf 107756703416376) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 11208302727) (lf 3244337) (lf 11208302727) (lf 11208302727)) (node (lf 96218878664843) (lf 1135043458626453624) (lf 96218878664843) (lf 96218878664843)) (node (lf 128106595147913) (lf 927851487286640712) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846282987) (lf 1044916484390223892) (lf 16846282987) (lf 16846282987))) (node (node (lf 113809185431691) (lf 3375457) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015105904807) (lf 9150593946049359642640) (lf 105015105904807) (lf 105015105904807)) (node (lf 6510223433) (lf 950357389318963242) (lf 6510223433) (lf 6510223433)) (node (lf 16846315699) (lf 8707628905994274553894) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268876933) (lf 900799095143686160) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407757334) (lf 9150539907251877609496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885013) (lf 6493920521460625080328) (lf 16711885013) (lf 16711885013)) (node (lf 8389615731) (lf 9003074050948594499626) (lf 8389615731) (lf 8389615731))) (node (node (lf 6509813777) (lf 1135014320024813612) (lf 6509813777) (lf 6509813777)) (node (lf 105015642808479) (lf 9298059827641410191404) (lf 105015642808479) (lf 105015642808479)) (node (lf 1925351) (lf 8707908112678497615880) (lf 1925351) (lf 1925351)) (node (lf 1157563659344150720) (lf 1071986461069115448) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 84122371432583) (lf 3473723) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723179) (lf 864777999537651728) (lf 59927477723179) (lf 59927477723179)) (node (lf 7181279307) (lf 1135023667215827028) (lf 7181279307) (lf 7181279307)) (node (lf 138554371817700) (lf 7231889378995314442276) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 7600842263877932630150) (lf 3309929) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450033) (lf 6862963498122637312024) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 116010288382000) (lf 1745107) (lf 1745107)) (node (lf 16980549875) (lf 9445777892120896274470) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671546503) (lf 878297595049787416) (lf 10671546503) (lf 10671546503)) (node (lf 34638710399027) (lf 783713201681711134) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810635) (lf 6494019600652427411464) (lf 1810635) (lf 1810635)) (node (lf 68727329366077) (lf 1153018270220517424) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1315106069256880132) (lf 1008913531129298998) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1630403) (lf 8264979110216524578862) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 765690006005432334) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 1071971067906097212) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 1099005860212703292) (lf 155653)) (node (lf 11611185285) (lf 954870335869190202) (lf 11611185285) (lf 11611185285)) (node (lf 55531042086981) (lf 1008911881324986414) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 7674638246268285353998) (lf 15906709733) (lf 15906709733))) (node (node (lf 13490004103) (lf 3326269) (lf 13490004103) (lf 13490004103)) (node (lf 11068532859376786292772) (lf 9297870661063897497616) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388921925) (lf 1008916274136842312) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554371768492) (lf 9445498667844487168036) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1140973577) (lf 3408241) (lf 1140973577) (lf 1140973577)) (node (lf 1369121227842879504) (lf 8264916047727113371672) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 64327135043605) (lf 116010422599730) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114389) (lf 6567833617236861780010) (lf 16712114389) (lf 16712114389))) (node (node (lf 3825410071) (lf 105563317362712) (lf 3825410071) (lf 3825410071)) (node (lf 34638576115755) (lf 864793393640194078) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728667) (lf 7674611221371986198536) (lf 1728667) (lf 1728667)) (node (lf 114852675792886373586534460) (lf 8707746005082144538672) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335435) (lf 3277089) (lf 9445804926912800079934) (lf 1335435)) (node (lf 11879637157) (lf 136352529645688) (lf 11879637157) (lf 11879637157)) (node (lf 98531217785703672605851654) (lf 900825490804768822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 8707800029585975410702) (lf 16040927463) (lf 16040927463))) (node (node (lf 1400971) (lf 3490121) (lf 1400971) (lf 1400971)) (node (lf 26941189349391) (lf 7822239221555506102288) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300559) (lf 950352988990685192) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449976881) (lf 882795691481989156) (lf 7449976881) (lf 7449976881))) (node (node (lf 114910844559503) (lf 3539321) (lf 114910844559503) (lf 114910844559503)) (node (lf 11289920815357025861650) (lf 8264961083723387158552) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 974919) (lf 950373883335802942) (lf 974919) (lf 974919)) (node (lf 2023655) (lf 1062942977796014122) (lf 2023655) (lf 2023655))) (node (node (lf 3959644179) (lf 878304192522305566) (lf 3959644179) (lf 3959644179)) (node (lf 173731159187514) (lf 8265096195010743402526) (lf 173731159187514) (lf 173731159187514)) (node (lf 1810645) (lf 7674647250169005228040) (lf 1810645) (lf 1810645)) (node (lf 17249034431) (lf 1153019369732145202) (lf 17249034431) (lf 17249034431)))) (node (node (node (lf 1613957) (lf 3244331) (lf 8781713156148537688168) (lf 1613957)) (node (lf 1400875) (lf 954876383787122766) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1116998273187381306) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 7674611227969055965204) (lf 15638241481) (lf 15638241481))) (node (node (lf 25840603766799) (lf 3490133) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169870) (lf 8265042144118633463824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436465225) (lf 950352990869733412) (lf 5436465225) (lf 5436465225)) (node (lf 8657707057) (lf 9445777891021384646692) (lf 8657707057) (lf 8657707057))) (node (node (lf 46730922074117) (lf 878288798419763216) (lf 46730922074117) (lf 46730922074117)) (node (lf 134152365310100) (lf 900803493458673688) (lf 134152365310100) (lf 134152365310100)) (node (lf 5973385289) (lf 1099009165123027054) (lf 5973385289) (lf 5973385289)) (node (lf 141303956300009) (lf 8707746001783609655338) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 4228112399) (lf 107215270019116) (lf 4228112399) (lf 4228112399)) (node (lf 106115691372703) (lf 9150422824656682041388) (lf 106115691372703) (lf 106115691372703)) (node (lf 876645) (lf 8560145008904202862600) (lf 876645) (lf 876645)) (node (lf 8658034785) (lf 134148203708472) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208417415) (lf 3277107) (lf 11208417415) (lf 11208417415)) (node (lf 6862972516324592599178) (lf 6862873421732043227152) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128106595131529) (lf 113262583201868) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 8707745989688981749780) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113810124972175) (lf 3514795) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403384971407) (lf 6862900447727854010392) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858284177) (lf 950373881993625642) (lf 114912858284177) (lf 114912858284177)) (node (lf 68727329415253) (lf 8707655927592038826022) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14295408773) (lf 954852740864573456) (lf 14295408773) (lf 14295408773)) (node (lf 855784546461073558) (lf 6420241643651337650206) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711885001) (lf 6493992579054663139336) (lf 16711885001) (lf 16711885001)) (node (lf 16980599019) (lf 96761050234928) (lf 16980599019) (lf 16980599019))) (node (node (lf 319523) (lf 107214061273134) (lf 319523) (lf 319523)) (node (lf 141300197744817) (lf 8265069181109560524844) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925315) (lf 9445831918823750402056) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 1153055653616320568) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 3408145) (lf 1153051255569743932) (lf 548883)) (node (lf 10847144912193109418018) (lf 109964049014856) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115943859833552900) (lf 1008901980485681198) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 78069352562702) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370117) (lf 3350935) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577771) (lf 7379472327789397770256) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947140) (lf 9298167929425630068808) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927759) (lf 7231916400593078714404) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957263) (lf 3506545) (lf 5435957263) (lf 5435957263)) (node (lf 12953460911) (lf 864786796167675928) (lf 12953460911) (lf 12953460911)) (node (lf 102762974708232082422267924) (lf 14160461880) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443547861) (lf 7231916403891613597738) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825410057) (lf 107212584878104) (lf 3825410057) (lf 3825410057)) (node (lf 105015911276699) (lf 105563720089630) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126020867216195738) (lf 9445498652451324379144) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 141304224719085) (lf 9002947953457562779696) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1089541) (lf 3227941) (lf 8707908145663846449220) (lf 1089541)) (node (lf 15637815463) (lf 927851487487967304) (lf 15637815463) (lf 15637815463)) (node (lf 15503843527) (lf 1008911881861857334) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 8781695092272004923406) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3457357) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060967) (lf 7822257235954015617040) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405532684431) (lf 950373879711924232) (lf 131405532684431) (lf 131405532684431)) (node (lf 8657952849) (lf 1071946878650122276) (lf 8657952849) (lf 8657952849))) (node (node (lf 114910844559497) (lf 3391869) (lf 114910844559497) (lf 114910844559497)) (node (lf 16308953267) (lf 837753098675372056) (lf 16308953267) (lf 16308953267)) (node (lf 1777863) (lf 950373883738456132) (lf 1777863) (lf 1777863)) (node (lf 70926621139049) (lf 882798990016872490) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 1532059) (lf 107212987531294) (lf 1532059) (lf 1532059)) (node (lf 34638576148527) (lf 6715398563727063498796) (lf 34638576148527) (lf 34638576148527)) (node (lf 778271) (lf 1098953083654176776) (lf 778271) (lf 778271)) (node (lf 16846348479) (lf 8560226096787239862322) (lf 16846348479) (lf 16846348479)))) (node (node (node (lf 1105927) (lf 3457325) (lf 9445804950002544263272) (lf 1105927)) (node (lf 58827831894059) (lf 1008922877850550356) (lf 58827831894059) (lf 58827831894059)) (node (lf 99135754527527676485877768) (lf 1008908577555447866) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742763) (lf 792714902304587796) (lf 7315742763) (lf 7315742763))) (node (node (lf 81604190059559036492267526) (lf 3424599) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221931) (lf 1008885487811264528) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436465169) (lf 1062965521542905892) (lf 5436465169) (lf 5436465169)) (node (lf 13577380159482652917808) (lf 9445804912619148918820) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 10268876947) (lf 878301992559493136) (lf 10268876947) (lf 10268876947)) (node (lf 31339772796967) (lf 927825091357147160) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967257) (lf 7231763262812585050120) (lf 8120967257) (lf 8120967257)) (node (lf 9445854497302812360920) (lf 9002947950159027896362) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 87421510402190) (lf 954857689941966892) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953575583) (lf 954868685662224428) (lf 12953575583) (lf 12953575583)) (node (lf 942187) (lf 8707745983091911983112) (lf 942187) (lf 942187)) (node (lf 17249018081) (lf 1062957271447273528) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 40133852274697) (lf 3506487) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 8264825971336519286800) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7969930299079227113608) (lf 138551351017548) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693613) (lf 9445795896623801139220) (lf 7315693613) (lf 7315693613))) (node (node (lf 113811198697611) (lf 3228003) (lf 113811198697611) (lf 113811198697611)) (node (lf 131404458745999) (lf 7600770210677578252312) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912791167120) (lf 1062965521945559082) (lf 114912791167120) (lf 114912791167120)) (node (lf 68727329300565) (lf 1044926379994873894) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3691175943) (lf 1116971880478695440) (lf 3691175943) (lf 3691175943)) (node (lf 1107989974220062870) (lf 7379472335485979164702) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778333) (lf 8560027915313891016712) (lf 778333) (lf 778333)) (node (lf 2056379) (lf 855780690384879664) (lf 2056379) (lf 2056379))) (node (node (lf 1368227) (lf 1116999921649516590) (lf 1368227) (lf 1368227)) (node (lf 140750441922736) (lf 9150593961442522431532) (lf 140750441922736) (lf 140750441922736)) (node (lf 1597603) (lf 7674584203072756809742) (lf 1597603) (lf 1597603)) (node (lf 3449251) (lf 936856480001851452) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 7674728344649111994430) (lf 1204357)) (node (lf 12282355879) (lf 113262785462350) (lf 12282355879) (lf 12282355879)) (node (lf 1026937276696404162) (lf 9150539919346505515054) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547813) (lf 1044913185855340558) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490069641) (lf 3260741) (lf 13490069641) (lf 13490069641)) (node (lf 11879686309) (lf 9150359758868735950864) (lf 11879686309) (lf 11879686309)) (node (lf 12249124504285802504260) (lf 1117015860944044108) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040943791) (lf 9445525689442251440164) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398537) (lf 3342709) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879686289) (lf 7822203197156533583896) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 127550328823868) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 9002803834970951778346) (lf 8121147447) (lf 8121147447))) (node (node (lf 84122707067016) (lf 1008913529116033048) (lf 84122707067016) (lf 84122707067016)) (node (lf 855786745484361882) (lf 1116998271308333086) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389402717) (lf 7231916385199915925512) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 9445777897618454413360) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 8707908152260916215888) (lf 2483200005)) (node (lf 15637717129) (lf 1135017070347386952) (lf 15637717129) (lf 15637717129)) (node (lf 44535120453701) (lf 8265096208204882935862) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 6272631656766815633428) (lf 1908841) (lf 1908841))) (node (node (lf 11611021451) (lf 3440975) (lf 11611021451) (lf 11611021451)) (node (lf 25841409253391) (lf 927847086018904080) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071971074416623758) (lf 1098994316682887176) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7315726417) (lf 8560172045895129923620) (lf 7315726417) (lf 7315726417))) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 9297996766251510611992) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023635) (lf 1062977069569114216) (lf 2023635) (lf 2023635)) (node (lf 66528306077753) (lf 1071950177185005610) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 1008913529518686238) (lf 12550627475) (lf 12550627475)) (node (lf 11732412989545260630046) (lf 864791195556429868) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 141302345474257) (lf 936823494652952584) (lf 141302345474257) (lf 141302345474257)) (node (lf 140754267586750) (lf 9003074055346641010738) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 4765048839) (lf 3522863) (lf 9445831973799331790956) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 1117015865977405536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 110514274869385) (lf 9298167921729048674362) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 1062930883168108564) (lf 16846266603) (lf 16846266603))) (node (node (lf 81605370723245044522893318) (lf 3391835) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015240155279) (lf 8265096187314162008080) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510223437) (lf 116009617293350) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 765703199876530214) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876933) (lf 105564056190992) (lf 10268876933) (lf 10268876933)) (node (lf 34638307680295) (lf 8265069170114444247064) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901657) (lf 9002650693891923230728) (lf 8120901657) (lf 8120901657)) (node (lf 1153058410315186392) (lf 9003056036550084984874) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 855771350710796430) (lf 1116987276527599660) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015911243935) (lf 900814488574951468) (lf 105015911243935) (lf 105015911243935)) (node (lf 1990885) (lf 8781587002582412951560) (lf 1990885) (lf 1990885)) (node (lf 141304224751809) (lf 1062977062656868408) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9740205143286557491204) (lf 3309881) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926672416811) (lf 6420178585559972954128) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443753096) (lf 1135020368680943694) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792233005) (lf 765702100364902436) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113811198828687) (lf 3178857) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 9297870665461944008728) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 1153037514493132842) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 8707745999584586399782) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282175639) (lf 878288798956634136) (lf 12282175639) (lf 12282175639)) (node (lf 1405189058262908952) (lf 9150359766565317345310) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 614427) (lf 747672308961034248) (lf 614427) (lf 614427)) (node (lf 70926889558125) (lf 1062946276330930224) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1315075282931302404) (lf 107214598144054) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 581699) (lf 864791195690647598) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 8707610878401625505806) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 1153029265336860732) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 8707800055974254477374) (lf 1204359)) (node (lf 15503646887) (lf 123158188548192) (lf 15503646887) (lf 15503646887)) (node (lf 1026937276495052932) (lf 864793395250806838) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 7674728318260832927758) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 3375433) (lf 2885804043) (lf 2885804043)) (node (lf 1062946280693907620) (lf 8264925050528321617936) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100948774286038799349235726) (lf 9298167936022699835476) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1076488969238724782) (lf 1062939679261130788) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11879456911) (lf 3424633) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 864791194214252568) (lf 1466419) (lf 1466419)) (node (lf 778329) (lf 130856044576828) (lf 778329) (lf 778329)) (node (lf 16712130791) (lf 9445534699940041080874) (lf 16712130791) (lf 16712130791))) (node (node (lf 118757524684936) (lf 878296495940796446) (lf 118757524684936) (lf 118757524684936)) (node (lf 1126002723126591642) (lf 1008893184392658974) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305045) (lf 8781442887394336833544) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054703836) (lf 9445804919216218685488) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 9003074071839315427408) (lf 10000343173)) (node (lf 1044931881714614408) (lf 123156241842252) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729796874309) (lf 105565599137850) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016103) (lf 747678906030800916) (lf 16712016103) (lf 16712016103))) (node (node (lf 1417361) (lf 3375445) (lf 1417361) (lf 1417361)) (node (lf 61026049810447) (lf 1135012668878323728) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750412365) (lf 950352989795991572) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315529777) (lf 9445669804630327558180) (lf 7315529777) (lf 7315529777))) (node (node (lf 12013756563) (lf 734170311808974864) (lf 12013756563) (lf 12013756563)) (node (lf 16443023509) (lf 954868684320047128) (lf 16443023509) (lf 16443023509)) (node (lf 2023575) (lf 1071986467847127148) (lf 2023575) (lf 2023575)) (node (lf 113643749955258445950812216) (lf 9002866885365735079978) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14765211796) (lf 878297596391964716) (lf 14765211796) (lf 14765211796)) (node (lf 106115691405487) (lf 9297978762848117375020) (lf 106115691405487) (lf 106115691405487)) (node (lf 140752589652184) (lf 1098953083654209544) (lf 140752589652184) (lf 140752589652184)) (node (lf 2105473) (lf 114354578489400) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355786375) (lf 3326257) (lf 13355786375) (lf 13355786375)) (node (lf 129204361732267) (lf 5829855753602429288464) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311039013061) (lf 954873085050912840) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943819) (lf 1062930883168141332) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365063) (lf 3408225) (lf 87420906365063) (lf 87420906365063)) (node (lf 96218744414351) (lf 9298167898639304491024) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750363153) (lf 116009885696042) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056519836713138) (lf 6567833615037838524454) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295441557) (lf 900827137522073616) (lf 14295441557) (lf 14295441557)) (node (lf 105015642841255) (lf 9298113859841822457880) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 666607515668217864) (lf 14564368537) (lf 14564368537)) (node (lf 8389615723) (lf 9445795908718429044778) (lf 8389615723) (lf 8389615723))) (node (node (lf 6509764625) (lf 878304193596047406) (lf 6509764625) (lf 6509764625)) (node (lf 12819292335) (lf 927836086473424940) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 8781695088973470040072) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 1099008059235991608) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9731907719) (lf 3522875) (lf 9731907719) (lf 9731907719)) (node (lf 33538393350181) (lf 711647911062257680) (lf 33538393350181) (lf 33538393350181)) (node (lf 5167996939) (lf 1117015865776078944) (lf 5167996939) (lf 5167996939)) (node (lf 1135037413930598572) (lf 7674611236765148987428) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7600842271574581174410) (lf 3342697) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 26941189365777) (lf 864785696656031768) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728707) (lf 950373882396278832) (lf 1728707) (lf 1728707)) (node (lf 16443662549) (lf 8781713119864653971494) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282224791) (lf 878301993096364056) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399019) (lf 8264925058224903012382) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056413) (lf 765686707202113544) (lf 2056413) (lf 2056413)) (node (lf 114852675792889672658419804) (lf 8707718983484380266544) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10773348923200854310916) (lf 105565599850554) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663171) (lf 900825490267897902) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 7674611224670521081870) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 1098992666072973372) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90119) (lf 3244303) (lf 1153049056546455612) (lf 90119)) (node (lf 15369281669) (lf 1008913531397734458) (lf 15369281669) (lf 15369281669)) (node (lf 46734412128261) (lf 1116998272382074926) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 8707655914397899292686) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432581) (lf 3162431) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068532865974057410602) (lf 6420241635954756255760) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 59928551710789) (lf 1135017065582264392) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 792723698129174564) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854089) (lf 3441009) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879702701) (lf 9150359763266782461976) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632900) (lf 1044932977064828978) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 792726996664057898) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1677893641) (lf 107215269855256) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558541550665754) (lf 8264979101420431556638) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056395) (lf 8560054936911655288840) (lf 2056395) (lf 2056395)) (node (lf 141304224768245) (lf 8560226095687728234544) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 1597579) (lf 3293473) (lf 8707800059272789360708) (lf 1597579)) (node (lf 11208532105) (lf 138551351337084) (lf 11208532105) (lf 11208532105)) (node (lf 13893181639) (lf 105565330702390) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 8781587005880947834894) (lf 16577798375) (lf 16577798375))) (node (node (lf 1663115) (lf 3375437) (lf 1663115) (lf 1663115)) (node (lf 61026184060971) (lf 8264961079325340647440) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405666967695) (lf 950357387037261832) (lf 131405666967695) (lf 131405666967695)) (node (lf 8657952873) (lf 936838887815741476) (lf 8657952873) (lf 8657952873))) (node (node (lf 11879456905) (lf 3187075) (lf 11879456905) (lf 11879456905)) (node (lf 92487031319406406267060242) (lf 9297978751853001097240) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 581655) (lf 1044939574134595646) (lf 581655) (lf 581655)) (node (lf 2023607) (lf 1098971775351849002) (lf 2023607) (lf 2023607))) (node (node (lf 1302683) (lf 105564056305694) (lf 1302683) (lf 1302683)) (node (lf 1423205656064114732) (lf 9150593953745941037086) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2072797) (lf 74770817679368) (lf 2072797) (lf 2072797)) (node (lf 17249001711) (lf 8707718984583891894322) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 11074183301) (lf 3260715) (lf 9003074085033454960744) (lf 11074183301)) (node (lf 32438747504683) (lf 1008919579315667022) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874249) (lf 1135012671696896058) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016073) (lf 8707628896098669903892) (lf 16712016073) (lf 16712016073))) (node (node (lf 43432789811215) (lf 3539285) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524510375) (lf 9298059812248247402512) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523123217) (lf 950356289404665892) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577380159482921549904) (lf 8781713118765142343716) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 1243006692703223812) (lf 783705504496336912) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16375906452) (lf 8265042148516679974936) (lf 16375906452) (lf 16375906452)) (node (lf 8120901717) (lf 6272532570977943535624) (lf 8120901717) (lf 8120901717)) (node (lf 141303956283625) (lf 8560226092389193351210) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86441664369572064459407374) (lf 900827139401121836) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 900825490133680172) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 8707718961494147710984) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 140746078781496) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695816810658) (lf 864774701002719248) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 128107668971721) (lf 116561118134348) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941613) (lf 9445615752638705991700) (lf 1941613) (lf 1941613))) (node (node (lf 113811198713999) (lf 3539297) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105872015) (lf 864778000074522648) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085573265) (lf 1044928579018317866) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727597867109) (lf 91263492096038) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2080579607) (lf 954870333050617872) (lf 2080579607) (lf 2080579607)) (node (lf 1107989974220161190) (lf 6715389548831227346974) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564270233) (lf 738665109706276872) (lf 14564270233) (lf 14564270233)) (node (lf 16980598971) (lf 1062946276330897456) (lf 16980598971) (lf 16980598971))) (node (node (lf 352291) (lf 954870335063883822) (lf 352291) (lf 352291)) (node (lf 12953567408) (lf 8265096202707324796972) (lf 12953567408) (lf 12953567408)) (node (lf 1925283) (lf 666610814203101198) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 1062953972912341052) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 1099009158747635772) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 109964250579016) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377215173) (lf 8265069182209072152622) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 1062927584633225230) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490004101) (lf 3547567) (lf 13490004101) (lf 13490004101)) (node (lf 11611234469) (lf 774698305845559312) (lf 11611234469) (lf 11611234469)) (node (lf 12249052440094493458500) (lf 1008919572671742028) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7449731119) (lf 7674638258362913259556) (lf 7449731119) (lf 7449731119))) (node (node (lf 44533509398543) (lf 3178869) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879702673) (lf 7379481339386699038744) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726246480931749908) (lf 129756532932664) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298276040563618513108) (lf 7674638261661448142890) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5973155865) (lf 927848735823216664) (lf 5973155865) (lf 5973155865)) (node (lf 138001528610995) (lf 927847086958428190) (lf 138001528610995) (lf 138001528610995)) (node (lf 1810525) (lf 6567833598545164107784) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 9445669811227397324848) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 9445777908613570691140) (lf 1409359877)) (node (lf 15637733513) (lf 954873085252239432) (lf 15637733513) (lf 15637733513)) (node (lf 13893165191) (lf 1135012671428460598) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 8781713106670514438158) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 3490125) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994319) (lf 8264979093723850162192) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071971074416656582) (lf 936823495659749384) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8657952817) (lf 1153011673150750756) (lf 8657952817) (lf 8657952817))) (node (node (lf 936845489248256136) (lf 3416479) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12550824083) (lf 7822257240352062128152) (lf 12550824083) (lf 12550824083)) (node (lf 2023641) (lf 1062965523690389572) (lf 2023641) (lf 2023641)) (node (lf 66528440295481) (lf 936842186350624810) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10671579283) (lf 927848736225869854) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148511) (lf 6862972516317008347180) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 1152996279987929096) (lf 1843297) (lf 1843297)) (node (lf 16846282943) (lf 8707800049377184710706) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 1006706695) (lf 3506477) (lf 9445831971600308535400) (lf 1006706695)) (node (lf 90067113590792198824411146) (lf 1117009268907638868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99135754527527676485861384) (lf 1135009369000869946) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960491) (lf 7674638249566820237332) (lf 7449960491) (lf 7449960491))) (node (node (lf 81605370723237347941498886) (lf 3473751) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155303) (lf 1134986279256686608) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750395977) (lf 1071972720797663268) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577380158383141290032) (lf 9445831934216913190948) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 10268876947) (lf 837748700024881168) (lf 10268876947) (lf 10268876947)) (node (lf 34638441930791) (lf 954846689524023320) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288921) (lf 7674485120582419595272) (lf 6510288921) (lf 6510288921)) (node (lf 1153058410315284712) (lf 9445669807928862441514) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 104464276209814) (lf 954870334929666092) (lf 104464276209814) (lf 104464276209814)) (node (lf 105015911309487) (lf 1008911881190768684) (lf 105015911309487) (lf 105015911309487)) (node (lf 106994141370981130044981282) (lf 8781532959386884407304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 1153029265336860728) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9739988966106397196292) (lf 3178809) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 9150269686876188377104) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 954876383585796174) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8389501005) (lf 9445804903823055896596) (lf 8389501005) (lf 8389501005))) (node (node (lf 96217938911367) (lf 3260771) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 7822131139562495524888) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123159329751184) (lf 1062942977796333610) (lf 123159329751184) (lf 123159329751184)) (node (lf 13724936103172250681444) (lf 1062940778772791334) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268893331) (lf 1116999919636250640) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136281) (lf 774706002426953758) (lf 66524279136281) (lf 66524279136281)) (node (lf 761931) (lf 8707601867903835865096) (lf 761931) (lf 761931)) (node (lf 16846315707) (lf 882802288551755824) (lf 16846315707) (lf 16846315707))) (node (node (lf 1400995) (lf 1135014320159031342) (lf 1400995) (lf 1400995)) (node (lf 140750441922736) (lf 9298167914032467279916) (lf 140750441922736) (lf 140750441922736)) (node (lf 8929278100447367282850) (lf 8707601871202370748430) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3482023) (lf 1044942872669356092) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 8560172060188781084734) (lf 1335429)) (node (lf 11745419399) (lf 116561118781524) (lf 11745419399) (lf 11745419399)) (node (lf 954873085387358340) (lf 9150593962542034059310) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15369543845) (lf 1062927584633257998) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490135177) (lf 3293509) (lf 13490135177) (lf 13490135177)) (node (lf 130304007577765) (lf 9297933711458680799248) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 1135030259721961548) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 7674647265562168016932) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 3252619) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 8264925054926368129048) (lf 106114751766673) (lf 106114751766673)) (node (lf 8117540287063797563540) (lf 127557509644348) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986798647) (lf 9445525692740786323498) (lf 7986798647) (lf 7986798647))) (node (node (lf 972861642219094152) (lf 1116999920173121560) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126004372998078634) (lf 1135012669817847838) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241820749) (lf 7674638242969750470664) (lf 6241820749) (lf 6241820749)) (node (lf 1153060609606975724) (lf 8781713125362212110384) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 8781695128555888640080) (lf 4630683653)) (node (lf 15637815433) (lf 113262784528460) (lf 15637815433) (lf 15637815433)) (node (lf 57729259987013) (lf 9150593966940080570422) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032777) (lf 6493992585651732906004) (lf 8121032777) (lf 8121032777))) (node (node (lf 1417355) (lf 3457359) (lf 1417355) (lf 1417355)) (node (lf 61026049810471) (lf 954868683783176208) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071970524325265550) (lf 950352989393338382) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7315726385) (lf 8707745998485074772004) (lf 7315726385) (lf 7315726385))) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (node (lf 12013838485) (lf 900825488791502872) (lf 12013838485) (lf 12013838485)) (node (lf 1728663) (lf 1071984262045827155) (lf 1728663) (lf 1728663)) (node (lf 70926621024313) (lf 1098971775351881770) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12550627467) (lf 1116999920575774750) (lf 12550627467) (lf 12550627467)) (node (lf 1432179320012783646) (lf 819749695282135084) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 141302345441489) (lf 1044909887320457224) (lf 141302345441489) (lf 141302345441489)) (node (lf 140754267521214) (lf 9445795913116475555890) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 9597689991) (lf 3178801) (lf 9445831974898843418734) (lf 9597689991)) (node (lf 90068884532267569981440010) (lf 1135030262339436640) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107132035271) (lf 9298276008120105762874) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 882786895388966932) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 3490139) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458762415) (lf 9150539902853831098384) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750395921) (lf 1044951123167608870) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 765703200144965670) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253525) (lf 105562780491792) (lf 1253525) (lf 1253525)) (node (lf 93696104730989123407855638) (lf 9298086838244058185752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272277) (lf 9445372551661757775880) (lf 15101272277) (lf 15101272277)) (node (lf 1153058410180968664) (lf 9445777894319919530026) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 2080579601) (lf 1116999921515298860) (lf 2080579601) (lf 2080579601)) (node (lf 12819325103) (lf 8265042159511796252716) (lf 12819325103) (lf 12819325103)) (node (lf 1876163) (lf 9002947931467330224136) (lf 1876163) (lf 1876163)) (node (lf 141304224555201) (lf 1071984262045827128) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 9740205143287027277830) (lf 3359035) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 33538124898341) (lf 6715326490739862650896) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 1008922877649223764) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 765702100633337892) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6420178585566483398790) (lf 3211625) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 6420241640352802766872) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 696403) (lf 950357389721616432) (lf 696403) (lf 696403)) (node (lf 16712114419) (lf 9445669805729839185958) (lf 16712114419) (lf 16712114419))) (node (node (lf 10671546515) (lf 774708756306296856) (lf 10671546515) (lf 10671546515)) (node (lf 171531867463704) (lf 9297933719155262193694) (lf 171531867463704) (lf 171531867463704)) (node (lf 104576584825608356753915930) (lf 7674593206973476683784) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889558077) (lf 1071953475719888944) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1315106069726666786) (lf 927848737836482614) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 614467) (lf 8264961095818015064110) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 6494019603950962294798) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 1044949469739221052) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 9445669818923978719294) (lf 1335431)) (node (lf 100617059360903) (lf 123158187999299) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 8264979114614571089974) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 8560172033800502018062) (lf 7449927751) (lf 7449927751))) (node (node (lf 9814001136677396004875) (lf 3408201) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 1433647) (lf 9150368766067990708240) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 9298276022413756923988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976937) (lf 1098968476816965668) (lf 7449976937) (lf 7449976937))) (node (node (lf 14026940559) (lf 3449251) (lf 14026940559) (lf 14026940559)) (node (lf 11289668611578869858322) (lf 7379517368183718068248) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 974937) (lf 134154579509308) (lf 974937) (lf 974937)) (node (lf 16712130743) (lf 93462515351594) (lf 16712130743) (lf 16712130743))) (node (node (lf 118757524668552) (lf 878297595452440606) (lf 118757524668552) (lf 118757524668552)) (node (lf 68723570860077) (lf 1134993975838081054) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980386013) (lf 9002803816279254106120) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609204256988) (lf 1062947375842525234) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 9445795929609149972560) (lf 13221568645)) (node (lf 127554490237064) (lf 123158389325900) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535120437257) (lf 927847088837476410) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 6494019607249497178132) (lf 15638257865) (lf 15638257865))) (node (node (lf 1417349) (lf 3391829) (lf 1417349) (lf 1417349)) (node (lf 34637770711055) (lf 900799095412162576) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436465229) (lf 116008409333780) (lf 5436465229) (lf 5436465229)) (node (lf 8657903697) (lf 8707908128071660404772) (lf 8657903697) (lf 8657903697))) (node (node (lf 7748434236364146507923) (lf 684626312694005776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11946721428) (lf 1008911879848591384) (lf 11946721428) (lf 11946721428)) (node (lf 1108004269683425430) (lf 1099008065611399276) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 113643491687329514818043960) (lf 9445588743135569625130) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1302559) (lf 105564659351587) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 864793394579718188) (lf 106115691405471) (lf 106115691405471)) (node (lf 140752589652176) (lf 1152996279987961864) (lf 140752589652176) (lf 140752589652176)) (node (lf 8658067577) (lf 127550328635448) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10134610055) (lf 3162419) (lf 10134610055) (lf 10134610055)) (node (lf 102815948431499) (lf 6346364587667236257808) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035269) (lf 1008916280579457096) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 1071938082557100052) (lf 16040943787) (lf 16040943787))) (node (node (lf 96216999387271) (lf 3440993) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384971431) (lf 9298275985030361579536) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436416017) (lf 116009885728810) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 792724797909237798) (lf 2007157) (lf 2007157))) (node (node (lf 1220741) (lf 89619861962768) (lf 1220741) (lf 1220741)) (node (lf 135801968418983) (lf 9150593950447406153752) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272265) (lf 7674512142180183867400) (lf 15101272265) (lf 15101272265)) (node (lf 8389615675) (lf 9445804915917683802154) (lf 8389615675) (lf 8389615675))) (node (node (lf 158331687862288) (lf 105564794544174) (lf 158331687862288) (lf 158331687862288)) (node (lf 12819292319) (lf 1008900880974053420) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 9003074032256896827400) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 1153051255569743928) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110510650499207) (lf 3178813) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416805) (lf 7822131135164449013776) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772278987) (lf 1135030264285593696) (lf 15772278987) (lf 15772278987)) (node (lf 130307833233580) (lf 8560054952304818077732) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7600842271574581174406) (lf 3162479) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288719405) (lf 7379472332187444281368) (lf 3288719405) (lf 3288719405)) (node (lf 1990867) (lf 1044951123838697520) (lf 1990867) (lf 1990867)) (node (lf 139104933028069) (lf 9003074048749571244070) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 878304192119652376) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399003) (lf 9150368773764572102686) (lf 34638710399003) (lf 34638710399003)) (node (lf 1810587) (lf 765686707470549000) (lf 1810587) (lf 1810587)) (node (lf 114852675792889672658419772) (lf 9445588746434104508464) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1417381) (lf 107215270133818) (lf 1417381) (lf 1417381)) (node (lf 1613893) (lf 105564793831470) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 8707628892800135020558) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 1153035862406725692) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p39465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ec657c6551957195c2c64c1582fe0db244ac8370feb24a44214149844a0522245c37d1b6911d61638266829305246da4351856622546c2414988ea370c0a48dd709160dec1a8448b89161fd46c247e78fce219247cc1ad0731225614f82c1057e42d23facd77052a36a423a8dc3069e05246eb81e5219e357c0f580a504660ce46e88da50c3a04cc18f88610fc220dc106829f058209a432f8dd4891736a423a8dc31aee0d3c0a48dd703ca433c6af82b306fa08cc19c8dd11b4a1874099820d21aa0c7a23ac1491bae122c6da8dd308ea361413d864d1aee07948678d5f1b520ce46d28133069a0e0418f88630fca2114860825488eb05246eb8d77219e0a546d481eb0592010c11983391ba236941a680a51abe3694099861d03ca32b413482650bca198c32f83790722375418f88610fc220dc1068475058601346a7802b027e14ec0e584af0201122e2458db48de7417c0a3448b8292375c30a829503d632b43798d850292375c14a83391b4a0e046bb81e51b520d348678d5f02660c7c43087e1106e08cc6e8861d0fea1cdc6ec83e5091642da3fac1491bae35dc0f290cf1abe36a419c8da502660d341c0831f06e61fb642f892710dd1bce32c82c90cfa099c13487930f160e446d64351867236920a4cd7702920d441198dd086a30a546d4834f1b8636d40f2861d06a21dcc3bd87771ba6376430883e50cfa192c32986591baa361415b848b1a9e027485788370fc2210c12b839f04a5122e16a8441823a0c6a1a8cda90c3a1cd42f990cf1abe23e431c843321b61bcc48787df106a36a439a85f3219e357c30e88f90c7210cc86d86f312261f9c44a835306a20d3c02584411b91012e1fc804b0c2e1062220d0cf1abe10cc86d82951b521cd42f98dc30dbe32bc6558cad07e60ffc01b8441086e103429488c9119a1fd43f688db116a436460a8dcf1ba6122c33986b30b662fac6ec87d317cd373e47f861d195e184433f864b0ca619646ea8d851b9e42bc34884790939305614a861d17d2080c3398dd30cfe194c32c8d851b9e42bc60a82d51a9d437e6ec90dd8f56375286dc5030a0a3724868c3f90096185c20d48f99b521cd42f990cf1abe23dc3f089110de6140c2828dc911230fe40258617083905266bb90cf1abe36a41198dd10be61cd430e81490a0614146e483f90096185c20d84330c7223e43f3887321a105266bb82331ba218746d487350be6433c6af88911b920fe40258617029218e421984188293079447a88f70fbe1f8441a881308ea000400481489123433c6af803707fe0fcc1198dd10c3a0a546d487350be6079444887df106a083486888710fc2224c488840b21b61bca868d0d11b51436e14a877321b6374c3bd8db4a1b7184433e86530cb2373a448c3f30be62244487840d0de619bc3b986811ba543662d2851aa1af249c42050d1a0be0dd2867c2951b5243446e98611044a08cc19b833d1aee37446da8da51bae079430e834d0be61b4c86787730cfa194c32c8dd51b0a0adc1c0820d0642435641b90d392522182868c337067a36d46d28dd70ef617e4867c6d303d236a411282331aee37441a687350dde243c3ef883510be11d4866c0090645432e00d8268a19314c41b650c78ab243162d28518a1870b2413250c1813a353c08e8295013642fe02180c0a17b20d43ef886f06e542ee48b882ca173198c058826aa16f42bc6a748ed8fca23b42e750b59a9e375405590b38cbe09a2342c59d0aae16ea340c6810ba61a12857c1e700a60ad410750518c4a41bc6eb87331b51207649c881c81ff189432440fd81fa006c07f4ac19582137c26890ae9583414485784bf1581414626c84cd1905412e8259051208e1a84827504ba0a2412a858c4d10c6e40d2857cac9098a2afa82bc0510c3a083a828d0510d661a7c82b5051a0a21a9c82a4daf848208e43058648840b08140af83469b5b02c42c64baf8dae181c38748a3914636bc3988dac91471cdc39a8de4903302b42c647f18156196413647ef84e60e045d745279242248c3f787f1114620642268527032142b649090ab9216228a854cd771b2e0a846c250a78abe13a42dd50a581ba428a6e7d0a5056e375421e8dcea14b361421e8d82a147069c0e6446385be4282229c46308a614fa850c65f0d39427e1c583350bc609b2770c66104d13b6676c82b505563c3276ccee1054a3b6284ec39d21371dc43b785eea0eb41d40ea9099836200aa23ac61d042111be23a852d08dd425e1fc85130c26107284ac3f90c2e058c20e50938cba196c2c64aed8ace066a571cae301922bb2848c1a9035600aa847c5670339423646e908b925e22fa844c92f11b9123e23c848ea10f120425b508583d607b411f50838a7e1e842c647ad8a7e1eb42c648b98fe222e2840c76720ff09641cd507d884e12d283dc42709c612c283cc76d0f6d41de3b3879c872f197c136419f84ca09a40d686610cc616320cac19f0a6206521cac3970b160e5283ac177035e0752839c6930d2a03ea838c2eb044541be3038648a0db02f433f506b8cee19e42f750698366073a833c55506de1cf2832c6a90d464002831cb9518fa076c55d456d972a31f40ec8b408a3b13dc28e856d0a1541860d381cea0bf357c0c48da8a0bb37546e986a51b2d416e05180a70b190aee0f382bb06fa094282cc1e303f1) (ReplayFast.packedGroup 6 0x21048665121829235ac13b81e30576093c6ea809d05b2353a88fc5c904250ed608e8d4f038a0ed288ec2831b69446e86b8828a233004407b511785321a0244bc8d9112d44561658268a1531dcc33d860d1bae1eac85451138c02375a887c0a504d1441686c8828a1e305246b581e3053e0b5c8848250874f20b448b8881074d43be2d381bca16f09dc1418d851ba6029432c90b6a1bf014c10950cd85660df4128824f0b92001c10950bf853219f285bc28b04d542d6215802aa1531ddc6ec509787e614142054bb1908a245c41681f6922b1a740df849701a922160f885db0bc6088c43fc01d06690aee32782ba8eaf07c414f875710bf006c01182230bba0cd23abc29f03e2217c111801d00c20cd46a785e3054a1d5a42fc29f0bb618b41368dd5054e361220ec60d029235ac0168039006a37246af83f90a2610723f5c1e30c0207da3f0c77b07511f7e416891711020e823abc26d1b09122e2ac853e874b078c2fb81fc8667012484b414983fe36d442f8d85091619346e986110c9617342e28333045237446d483a50292365c3ab8dc306fa1b0433e8dd90ee61e341d18dd7110a1cd437787eb12291d5e199885f1b0a122c32787df1ba91d3e3a7852f0ead122e6da8333045237440a48d970916370c87883330fbf08a46e88149216e365a245c85f1b0a05246cb82a30916080c0a48d97066608a46e8885f1b0a079c1d2825110821f7c43f83a30d561adc3b98dd51ba61bc6329867c836f06dc0da802a8667217c0a490a91aee36140f383a51b520ccc3788da5069a083441b87e1108621846da838121fe173412846f18666217c0a490a91aee36141d28db50672375c3788dd30c9a1dec86f87e48de30524120860b0de2194c5d6c1ff0cfd1bc66ea81491b2e217c85481ff074a36146bb83330c9e1f943ef8857060a040c37890be8fcb079c41a8841041e001c129433383fe0ccc0a48d770c4237542e48da910be42a46c281e7074a365c3f2825104a6122c003809d1b86082c6a782ed106a2ec45d687df078a215c4378b65060a075c1b847e5829236a41998d7710be42a46c281e71082210c3ef87e110de20dc1b8820b000e1f946d2833720bd0cce0f581490482182c6bb86211baa18646d48d97069a0d3c6d290b500520ccc2f786531ba61aec86650df8fbe21fc1d450cda1be370a85ac85f029242a46d485c91aee18846ea834f1b8636140f383a5216a1f7c4208253013a353c17687ab07e22ec285ac1491b5209043058d77069a36946da83391bae0d2443f90ee8de31bc48668da503fe42d4011885f029242a46bb8d8503ce090430583391b6a375c88788410fbe21fc88286211baa444c6a7805304160d24877c3a503d60e841d483790ef60cd46e985e321dd444e42f8d85074a0bb4888c7f31b85441642f86f11aee44146c2510f8de242d404d885f029242a46bb8d8503ce0e941278253091617243278dc3215e439e6ea82ed1a9d1bc68668da503fe026c009885f029242a46c281e7074a20d441b87df0fc2243c42182530b8a1734325864d1ba6184419b83391abe375c87790e70de1433604d885f029242a46c281e7074a433441b87e11086093c1c08db4a19b026c3f2885f029242a46bb8d8503ce08341a68da88fcb217c0a490a91aee36140f383a50b92172c1298843108a1f843f28da9106e218c1a690cd0415443649c8918a217211486790aea16b07fc85a51098c9e3752882d0af0142353a85ac14910be42a40508d4f074a05246cb810b025e2a1a3eec7dd001d217e052885f221235da42fd0b51b8607fc6d4814903d6217c1a68da507160294132826b05c6440e32c905c90bf02940f290b51b8636a40a4910505c60b846a7885f106a1f7c43f910320b9441685a8dc303fe0e940a48d9703d60994134865f1baa0ab45d883bb175942d60ff8da90292365c0f591050fbe20d48858d7703ca0aa41a790f7041a082c31080532169442e0529109845237440ff81491b2e07ac35b86ab1ba6375432c82df04d1441e16e806104d2176c1115105814a21fc0a49103220a197c82e510590fe07fc1d281eb04d60de41d08db4a207080c0ff81eb0cb209ac33e8773074a0de41d18db4a20306d41cc50ff83ca0d34190485f853e43dc0298dc310be083a87ec835124e43ee42b8304a1f3245c44050f58b4e1e72879c1cb01ed43b60f2829f041a083c1aa80531b860b846a743a58292365c1d286111ba60a046da43a584de05246cb81eb1b6a09cc1408d851ba6029432c826b04d20de41d28dd7067a0ce46af8da91b4a04cc87690f31aed43b60f4829f069a0c7c43087e1106e43dc1068dc310bf18841718dd4874b09bc6da81491b2e0a046e982731b0a36a4052865903d609ac1bc8269074a1f7c41a885f21da36941c58dc321ee43d46bb50f7853e07941a7820d041618840298dd505ca353a87ac1491b2e43ce11482df1ba243c63558dd4a1db07a436990ed06410e96052865903d609ac1bc887f074a43be3b9867ca1db0d2c1a68dc305b635da875c6610b1943a60858d4ea1cf140c28290e31b9143961f985ff0a0a103240dc92710bd1fce1be83a08f3f1fcc40d47978f2e15f43cf50e387f21072870c7690db9436e4808912a1b3249c41a50cf8fca20e2479c5cf0fd623ca412c901104943063268250a16f1b043d58dd89b9f)) (q (ReplayFast.packedGroup 6 0x30212ac2551ba6093c0fa8829124e21041a880d503e205246b581e31a9e02743f58d7706ba44e415c8dd50c5a088c00e83350baa19fa368c1f110bd09560fa8829124e21041a881f1029235ac0f1864d071e095400d809b01424374129438f829235ac0f1829f05aa094c04e8d4e84ab03540fa882d122e220412a8d4f023a0304020905f032a2c0433783a884ab193412781f51052249c420835103e205246b581e3013a1fac1298d77057a0d741168dd51ba218b4111801d0da1093e1a880d5029235ac0f18379071636146da827703ea20a4493884121e2093c6e9864d11120952127c351071636140a48d6b1b6a09dc1bc81f51052249c42090f101aa078c1c7824f1113026c04e90731a9d0e3e1a8838f0716361406a81f1053e222400d80a121bb353c15e82b51baa35dc316835d0445222614f81491ad636d413b90731a9e0af444486531ba941ce08e80c10022010407b83bf20be065457e4889857a3754340867f0f5644a21dac60d0f310d4606a81f1029235ac8398351053e36d414182771ba6361432c910e86a30d4483983791b8603546d481f1029235ac6da828304ee374c6c28659014a09a4163912d21ba35dc41c834f122e22241da50dda0e603546d481f1029235ac0f180a51b6a0304141802d008a374c6e486590c0609a489690cba24a20d285bc29f058e44846c2507386a20de483950a9a1f220b2839cdb520a31f7c0fa4cad83060dda3f9c71b0a7d11d6316865f2196088a1a8cdc31b6a07c445181f5105a245c440814906a208fc06a84751ba632b43f9447583e2228c0fa882d122e220423a87f38fe6361223ac14906a208fc6e880d503e211d432f869f1ba932b632c847486a308b46bb8db503e203541a88da9069e05246b581e3114607d44148927106a448c1068d850c4243dc6ea865f04cd245603082229147052485b8d6a8fcb15a43f0c71b0ea5035606a828b1b0904f639986ee81ab03541378d771b6a07d441489270de6375409e8dd9105a245c440826f0532374c3bc83a88de7193c3f2413d9b5203546bb87ab0fc103560a48d6b04de078c0fa8829124e210406a862d027a0e366ea8d4f0573193c15e809d04a5035606a81831b6a09bc0a48d6b03ea20ac4948871071a20a44938805108208b46e88307062607c40f18223003a01340308d4f013a0ae46e186f3057a3754368837904aa192c32690511ba51b460a481f1066a1b5c3d583471bb2228c36846f3813a05246b581e3049e094c1bc864b0c9e0f8c48a8dd4857302741d582b919590e366d4834906e103560f8838d1aee035403082d1051636141378db503ea20b448b8881027a088c1ae9110827b01840fa882f120220544148927108217742ef821d0c5a3754327913d03e205246b581e3066a0de412a809b001600ac02086f281ab0e346bb813d051636146a780d505720af46e18dd5045a37443d58db51bb241443598dd2a0a309bc0fa882d122e220485483a881ab0a2c6c2809d071a35dc09e826f03e205246b581e31b6a32b4167835d03ea20a44938841100a094c127864f06f23754316869d0446125c189804d01aa06fc1f141f5829235ac0f181f4995b09bc0a48d6b03c6370c1be824f108a245c41681f70bfa0a646e9438d851636141378da9029235ac3f0838d1a9e1fae02982b503c61fac10785c30b9207dc88d887e8fd7078c41a8837124e24a4414884303ee171443f47e1829235ac13781e31b860d3c6da9123124e20a40fac1f70fd607d42fe8dd7083a374a1c6c38d051636143f08dd50f56376413781491ad6078c14c8dd30bfa07dc415892910e241ca3f0c1491ad609bc0f1864f056e18843f2820d124e20dc41489291086094c0019136871b0b54189838d21ba0a2c6c2826f0c9e0adc3f2892710522c340a48d6b03c6417c0fb833b22250e9e02f853e871b376416a831306920e346d481491ad604f41458d8504de32b41b7905f0da20de46da87e10fd61ddc1d348839202220a368c13903e205246b583350da21b5c6eb8db50c021fac3bb882f21b61bba656c2d5029208246568b0d056e0c5411f8dd514ce189434e87b10f5e12ac256858d22762b9c0e5853f20a22cfc3e185a7168541462b0855f20a22d0289dc1db0b422cfa1c6c38d03920f8a866c7610f3141ce6d4837306e21ccc82f87e18676375a09ec26f0532374c6da813d06921f8243fc09d056a094a3f0c1491ad6078c2fe8da903ee20b448b8881105624a4438837120be0cec3f08dd6827b09bc1458d850c9644ec6bb8da9029235ac0f182991ba617f46da81f71052249c3f28dd5106a21048668dc3105a245c44085e303e20c4c18a830707420de419a83e3004604f409d81cd0bc607c41ec887f20e51f9615b87e4a27b04c409c86f28fcb18843f246f3829235ac6af80350de543361a790cca27705246b582991ba617f41458d8504de078c0fb8db50c9609bc0a48d6b03c620a44938841227609541bc9138a27720a449388411b6a176c13781f1013602746a78061023a0b44111835d1b860aec8398dd4a273192c0a48d6b03c60954129837d053e370c1ae8884a26f09bc0a48d6b226b078c0fa51338b3a1462898c5650c8e1d4a897c1e305820832896c2c7059235dc87b8dc2a25716842df511581564452894c60d224f169c3cc5125924e20a40fd5123906a) (q (ReplayFast.packedGroup 6 0x247c435512f8cde4152896c71d0e3217ba892c1530055448e2d387670f314486156835aa23f0f343da858b039d44761e69060a2371dac3b485eea1c313fc8705113857a3dda888c76d07b21eea887c0e50961442627d8518a207181433e451589f61452471c8e511c543e62d38794a1ef056428c50f18ca607f2876c42b0a7d43a62cf8798a1cf0b4c1b650df8d2a1a642f750dd8dee1c0c2f750d58f9a2452865c5a70f35430e1948398a16f15a40cc50b3878a05f40e7505d8ad24172852c5690fbd42260bd90a4a0e706c406b81cca0bb055c0cc80b90166375e0b78173005522fe2b088be9bab19641344dd186520da26d4c0d7017200aa6cbc157037905560ac81bc829b05540a6802a9aef16845d8c5610f9a16f248ac5a10b79244e2138472918324bc49648bf8b421f642de48a3889e219645f8861925e227a423c91f11810f461e8817d20d1210e3b6871b0f9e0f043da47d38ac21f4a420c171033120e631287b2906b422449647df82ea066237ac6f50dfe17ba3e9c59f0fa616f23abc8e311ca248a379c17120d118c62ad875083f300e40fc45c58ab2169428b441d814a0b7c859438d80e60aee41a89270fed0946318862f0a7d07ee3b681f58e4e1ed209ec1491ad607ec6cb891503ea36d409e87de83fb181433f413d827a370c06a85c51b4907ee09e8dc3053e03546d281491ad6078c0fe8dd70c021b4c12883851b0a0b2c16382cd1a9e35dc6ea805306aa18841098835106e249c494882910c20c8c00281fa84a303546d281fd1bae1b4c0a48d6b027a370c14f81e304a2361415d8d7705a20e346a7809d04ae211448b886306420d2c6d442bb84a2361406a8da503fa375c36981491ad604f46e1829f03c60d541908865120220ec423841d1a9e0b646ea864f0c420aea20ec09d00a6447c12b425181aa36940fe8dd70da605246b5813d1b860a7c0f182cb058e0b346a78d771baa0d5402986210642435410941fd829235ac20e81fd0be217f46e982510b9b0a3432c867e84a310740fe813d1b8603546d281491ad636141c286f31a9e0b446bb85cd06aa211448b82508b9b04f46e180d51b4a0e1414f85cc84a3171c0f182508de704f437981491ad610740fe85f71ba2030c11682f88de710740fe85c3027a370c14f80d51b4a05246b581e3059a0b4c16c8d851aee353c1c2835500a60274109889504ad107609e8dc3053e03546d281491ad6078c2e4838d1aee0d5420e8dd5059a0b646c28d4f070a014c10988371252210c2e6d1211b69107606a8da5027a370c2e2829f029235ac0f1838d1aee172406a8da5027a370c1aa864f1b0a0b2c6a78053042620dc49488610b9a0c821c6c2c705a644246c241fd827a370c06a8da503fa0e341aa8d7705a6375430d822d1ba10e3609e8dc3053e03546d281491ad6078c1c68dd5059a0b4c16c8d851aee353c1c28053013a095c42289171072082a1c6c5cb027a370c14f80d51b4a05246b581e30c4235dc16382d11b0a353c1c2809d04ae211448b825190c60c820fec2511ba604f46e1829f01aa36940a48d6b071a24a4415884310c210746c281fd0b8b0dec6da41fd829235ac88e80d51b4a04f46e182c71aee0d540a48d6b03c60c7c00281fc883b078c1c2827921810e3641b82511ba636a409e8dc3053e03546d281491ad6078c8968d85070a09e45d890c086a3078c0fd4251883a04f46e1829f01aa36940a48d6b03c636d412882771b0a0b2c1638d4f1aee014c1aa90cb0425094606a8da5029235ac09e8dc306f60a7c0f181fd1052249c41a884104a242dc6c28d7705960d5486f8d4e8577084c0038256827b05246b581e3027a35dc16782db05d20b9c6cb8d851baa353c1388351057104f66da82bb1b0a05246b58277057604f46c242bb81aa36940a48d6b05920b8c6cb8dd50c4243b441a8927105224540fa413d83ea20a449381491ad61bcc3f590e681ab052406a813d04710a8e020802a827b228c82e81f5105e24044898829124e210406a8d971b5207c40a48d6b03c60a8c6e1835d0eae0e3444286d1057609b46a78d85013a0ae41298dd50b8a1734326862d1ba6088c00e8243066a1eac30286d71bb2375c33d877302790e361518dc320ba07d44148927108205246b581e305b60ba4173838d1b090aee41682428547052406a8d9711460a8c1a4875720ba07d4415892910b20c140f882bb048620b4874505d81aa365c0a48d6b122b09f46da42bb81aa365c45182a306921d5c0fa88291056249c494884110b20c1448a8d8520ba353c17582baa0bb03540858d96922b228c06a81f120b90a8e06a88a303e20a8c48a8d8520bb0b7c82e90518cb20294149826a922b0a8c14f80d51b2e05246b5827103ea20a441589271252210442c830505760bac87442bb9b2e05246b582711baa0aec6da42a381aa365c48a8d85054636a40a48d6b04e207d4415892910b20c1443883711052249c44381d70771245605288a301aa07c41cb910304d9228e0a48d6b01aa365c1bc8db504fa4142444c34f0c4244ba416c62b12290d464228917105a07d212ac0af0b19093e164865904cd03560f8824f01aa228c6da40d583e203541a8824f071e361412a8db4871f0294861425583ea20a4493884106a2095416b9109071d095612a80a1023a0d4406a831b10be0f3407b485f8022) (ReplayFast.packedGroup 6 0x486c2d9892d23c22f3290dc7c317a524b646e908b0a1224b45e452198a36012c1a351518ec21eda468c7c522a1052606a81490681109621288d0a3a31f248e852178f9207ea90ac6090831484e10a836c982b086c60a5107a20e1ce2908c7c10dd2419a42ec8f310b947463939160a20f149422450c18ec21eca84fc4790935425619b822906d541c61948364927314e43a9492f80921062496c3ff08022f1c494c64708dd249e3048414923f1c7c3a9491d807a00fc28b491780ba14fa488c1790055242e25f866f1203123424d88b1114d23fe2b491d091fb194c33f48f18b2a24b2293c5530a4d067e0f7819e91df010c84a48eb83e2427a0fcc60303f123a60f79106871f0a2c1c7424f83de093a43fc1e510fd11d60f7847491cb079c860420b83ca082a447c1ed20e10c9e0f48326864707a4191432183d20c82192c1e906490c7e0f4831e841f0794107421383ca084a106c1e50419094e0f3825284af079c12b440987e61022205c3f3081510361f9840c8a1b13dc28641f783c607da24ec5ab0939142e27b850a8a0f13dc283450f89ee143a2d9c5a90b65071e2d681c6894316ac250449b8b56126a24fc5ab093d2146447885090fb223c43e457791ca15da401c8e51005229647288a48fc7245c3f147fb922e1fea467c929119d23664948910912724a444948139252204a415c9291055027e485809e915b242c456484d9216213244dc91f1135235e48f891c919724bc46548a9925e22a2466c939119921de49c8876911b223447e4899911a2262212c8d90849209e46c88269017236440547ff91b21ffa445c901111521ce4808872902b240440a48d3924e234a3eec9270fb9235649388fe910f249c4434805924e20122e7c8ef0b9d234e47485ce91a323c42e748cf91d6173a2bbc8d70aed23364698576919723542bb4529919e14a244dc8cd0a51200e46885288fd3232c29444259136109204fc803013d003e3f4800e8fc71f8c007520f8c3a08460f28210a29b16a48a6520d834e482e0b881cea0cf1c5483351bf8ad246fa2e2c4fb0b89439601b90e4905b07b441642b983ce0ae288ac1ef222910760f7841c8fe307bc3f844638c5a118a770c1ef1dc10e5e0f78396882b0fe420a441b87f2106a36ec4ff0db904fe280813e844707b4111426583de099228dc4fb0a35145e27d851689070ff4241441787f2105a20cc3f9083110c61fd843084db07bc136426783de099a135c1ef04d509a60f782689ad705246b54da581aa369219ac1f10669469e3b091a6a33b0f1c8ce50e18e424382828c1ef20a142e60f790b8a41302e40599207805605340b78196a40b1684901c55f0b7948063de913ea3ff1d0c8f187c917a547f60d3817d07b607528fdc71b0ea914662ad85a509f6058c28c51f99fba14147e651f78afa06f28fac44f23e710045e451f1a11202cc08d91ef805647b60bb90a2a3d71354337903e8e0b109c27284728a331c1428c51e98b4e1c0486651e781c606cc1ea81d0a3c71ba45e684fb23c547968ee8afca3c7169436f81630a3120e63928838a3c316940de816102a6475a8c9c5a509f6058c8c951df97a647764e089c503b207745b58a8b23b7069c84491d9a1de05440af91d7816600aa8eac53d0331474e213853ea3a306640ca853d00d61d4c31a844ea39f24d4457c8e5115d4736462893490c3218445451cb90ca11228e4c0d701ba00aa496c54d0f8224b28e3c3670f0124b64968780a38b1d943b185eea38715fc8e0c58b0f39228648f88a08e3317bc37a87190e99218e48b8862a37f1c7c3aa510f884e139488751bd8e2a1d0287bc55d21ed07d61ef81f48a1313dc28451bb880240ba8dcc421089946de36791b5923a247c48351b3a1e21e5a8d8c7c7235f1c6c3a851ad89aa2f2287bc70b21ed231647288c4901f223c40748b1927222c26eac1ef1ba924264858908a35714c429e8750a3531c243ce51a78f8e469638d87b48de70f6437950f789f6168c87b4855911e2152429c90b10a524b639e836786ce24b2892d1890e790a8e0a882a282cb059489251a3836607528d0c5a30f39467e31b8448a2d313ec2d2816322d10d9e497891a86cb0d9429e8366a27b44f439c519d8e4e46628cdc15902ea15740cc51998f9645828cbc57d0afe0e628cac4f70dd2142a8c9c70b0a31464606f812e83f70f4c0fd518f8ac646360ba9140a317129c07e5189a116246a8c3c08700f600aa8c2c1a7230705f41ef81cea303069c0e6908901ae048c0a68196a18f13ec863487986ae0e1c434892f10f145fe27b84010a0d45e62b19178a2fb00ec060510da21a0d5a433c93910cd45ee2d091798fa216f20aac5a502a945de34a916ca21b4434433517582ae0fc40938194a2e7055c8b8c1ad21dd45be0a8802a919324e44648528a2db1c8439285eea2d7194c306867ea18b13ec86251698aba14628b3c55f0b7145960a081bca2c7055c87748b7921622da8b0c7610f69457e38585a30f31457631b9048a2b71f5c8aa515987b241a28abc7c922ab167c2de51538aa2454631b8740a167069c859514f82ae06528a6c54b09b616ca8a5d05b00554526059814ca28f03a401551458ad21d4429e9140a28705c48a0c157033144fe2b08914a27b1494226513b90e6173c48088eea27314f489bc3bf20d144ce27d913290d7)))) (q (q (ReplayFast.packedGroup 6 0x2040b98196a54b235c4509106a5470b9485052a18126065294fc47911994a76297853d032d4a6e0228416a5330114309841aa52f108484f52958b22150c267840124614a4e070802a81df0754074c0e901de00aa93cc5a72381223e030888ea383470487751f5a12206f247fcafd179e2f3493c8bc711fe2f442c887c5229a237c450863709b6150c06a819500d647d247fc8ff01aa46c62b4870123614a460488194a51f1f1c3b091f38e361eca47fcbcf24f22f1c26d8bcd0b22150c06a8bd30f86453446f88ff17a2488c344814100d6065247fcbcf24f22f1c26d8bd30f862f342c8914d11ba422c2a188df114247cc06a85090a0e050436f88fea51b128408386cca517190c2f746899142235c344528982e2428a943c57903794a1619f8baf068d49f629e819c951705c493e8a8aa50722dc470528188da11cc304927f808a438a93ec1db16d549e657e9278a4f715cc249527981aa49de04b8194a4eb05cc903527388e218d439c52718a6a1632936c42709dd498634387baa30305c48c04afd82ae03524dfc05b047503564df8afd01a949760229238a49f107c9274afd95fa153c2aa8bcf0fa62f4206ac9bf24da48ac4df926d0fa62f4492e80d515162bf45e69271178e01b431b81d716d6069c9308bc9114710042cb88a30a1149c64df855f22ad49be892850aa4db03545458afd03ba2f3a930c9bf028243ba4dfd25d137e49845e6526b82c6145a934c0450831498606a8a8b15fa075c5b59257834e43560b19260937f2bf406a8a8b03ba2f3c5e990d50ac22f443df89bea1ab03545458afd03ba2f3c2d085bd0f7a2f4c92b80d515162bf40ee90d5179d47368e6877ca4cf22a424a525797a226fe37489bf24ae246a4dfcafd01aa2a2c0eb8b6b034e2f4c4df9067039e0f7c5da52579152230492b525d8972035454584e109be2f3c92e8bc6a4cb03c4851526381420302930c5a50379497e29e81cea4bb168492dc55f0b7549660be90a2a4af16645e4866f24ab124c2b9877ca4a700fc04c52518e4e0f7c3dd524f80d611c2922c1ad0ece4912926c0570131492e1ec92498eda1ed291bc1ad0eda48da923c8b7104543b602f90eca48b1e6c3cc858d0c1a195c33f52438cce1252920c5390ea90f6e1ed9212a47f1c8c19686dca473416c06052338eda16328ffc60720de47c62ee870ea3c7113c195c8650a0d05e60bc832aa37b00ec060801b013146b684984ab090544f61b791bca11b109c25849c3a38a1e624dfc53102fa478c91c49118842127242ec03f082d1a2637486372279035634480d5179213445e387138b42429a382c17f12211a3684685068d132f3c8d680d4880702542b286470e09035657e80d5246613a42738bc9178e2f2c2a98421247e2f4431b840323e2472c9158bcc8807035491984e9178e48fc5e88bc909ce2f2c23c8afd0aa6040c4e189bf17a61a042cd866f080648f45e6859d0aae16f4094855308f2166c337923d179a1a240c681631ac11a262a984790b3619bc91e8bcd0aae1efc31b91ff123622a424944038cde1efc2cd863708f210842a98189030e113444e889f114242ac45888a9120e248424d848d0d9e1d04347868d0d12100c389885d060948fe6bb9232a47b1004284848d247722b44615239a0ce2ed291bc7b3094616328f7c0b3017247ba91ac3e1234d48c69188508a4672bf45e789c5138203540ec8fcb16d548c684588dd0b653f2e8448fcaa397165c20091cb0a1148ae2ab9156a453126c36392219172243290dc1630e1d47c62cf8141178e2f248f88bcd0aae145c8848707017210628f8c4210aa6165c2008449113e22a42474861889221842464fcb8172047c05991ee9cc705dc0154dc98cde1b2a6afc531214524e62b28647125b24e423841498172424206acafd1b9203547e5818d244a2f441b78bb50d0a2f344e089c50b42429c2dd852f0a62357c0a8815f125a052403e91d69abf357c0448e62925b057c0a8833b06d6086c8eb40d59b922bf44e089c5179e24b45e6818d03b203545b551df8c6a1d4a195c32b027d47763098418925b2bf45e7854f1f96477c7e58bcf15fa153c5e881d916d647744968089138227148f84e63978e140c5e484170802398a496c591125a486c2d94fcb9b92062457e4dc995fa3f2c9128bd1245648847e58afd0d0a2f342a4922517a227044e281410b42429c5e391f324522f4c87781ab035202e4015841700fa3722914c685179a1ba42cc9229245f462428352219f962bf49128bd1244248ae9158bd3245b167c3e485bea4571a145e685490dd21664285908b12361684914d0a70b7e2f1c3de86370e8548962b091e58b4216ea7e5cafd138227145e78fcb17a2489491491e516d648ac5e680d582c60352915c54f23bd48a69128afd179e27044e2814103b203545b55225979e27044e29225179a47945b59227834e42248f05225979e3f2c5e88afd0a9e48848efd1df244716443e086e90b6642342855221830e2bf28f2c1d915f93f2e5e791e51f9614645e640d5834e02e484480b323e200ac06a921d82ee04fa7e5cbcf15fa07645b592210a9e27044e28fcb243a417e04491f09f97140c57e81411792417c0448095178e105c2008fcaa44301ac57e8bcf0a9e061c0ec8b6b23ca487290fc62d0445487684481a7179e27044e28bd30b2a) (q (ReplayFast.packedGroup 6 0xfc304846508310a4632c8611052219fa9dbc2cd04d14ed60ac8516a76710cc32453b18c1e184c3cb53afa75e3cc475482711ee54ebe9d7827304fa39fa9d7ce9104ee3c429d6c65f25a94eae1a393a982720cd29d3c18700e94e9609484eea747047409584b0a7431f2c1f5539f8a9a1354557539d8f96432e3b090caa737080c3848340a733007c010916c9d173c2c74582771ed93fa67f493991d620a04751539984fa09fc7f34fe99d163df41418f6c9e7b4e6479e83811fd14e661c2837b1e6d4e5e9cb84db09aa28aa9cbca31098a291a572c9b7155f1f1497f4a79955e2b940ee81d914f14e563e289faa7270b349c852fda5fa1d029c8c65f04cd4e3e00b801922d9223e316888ea71b16742ab85bca717138426a8a68a7131edc3dc872522354e1e2c985b2a70b0f348e453838b264e0626a85b2a6ff03c4075802aa6fb177c2f2869ca6f7174c34e537984461c9431687baa6ef0e7c1238f32a6eb169428a535d8b4a4c728a3c1af26ba41840d381d102c205ec8a353738afa15fc1cd425184a2088a9b8c53b02f612c49b7c48100554db632b8482a6d7156423953698bb619225e7c041179d4d9e46b8740a39306bc8e453659af6061c71f52c1a5820d5a9b1c60504794d8610b82eea3c342448f051c9a39242660d781d303a205ec84c535fa2da1ee206cc0d901be00aa9aec5a520c206bc0d3853102f6074428b80a1008a00aa9adc1ab03524d66044807d00554d5e3af8780a6ab028407d4da9834e42240d78da903a14d4e88d91778f6a45dc3db505fa0be04ba9a8c1b303a14d3e298853b08e14d3621780e109614d2e2fb9059220a083a9a4c4d516592b9657281db14c906be0d78177039d475e05c91d6a68f23fc204521d835e48729a2c177226d4d0e39e83670f094d062d3933f834e06f247dc7ff11f54cf63b691390f694cee25384eea67311e424f425984b20e52731c17b1cc54cde07181d0a66b0c4c1f6533389ce16fa997c7d1265d4cc61898680a65f497c2de932d8a5e14c488f480390061d0292fc57f0afa0f3492f932b879a1ed2994c03b24994c9e2af84e90b814c963af866f0f054c8e07a81d0a643178c33f531f8906163296bd2d7038d4c760d681bc9247165c2008922a6372bd4542c1dd15094c662bb8934a62f075c55653158e2a4bd2989c26504d60b94988c76b0f75249633a8782918f14c42de481784e209fc13e8f328f3f09dc13c8f74887704d40c044378a9a4c420c8c4f7086e22f4463908b11921e7c48d819108761cfa28ec04921c51436073812e886f13dc28e850d2626064440b879f1192249421b53138872111446489190e7d4c462a3855516b14c3e2cb850aa61b119c22b853ea6174c2c2584c9b89a2228a5adcb5b0a9e326a985c2ed095d4c265ba81d9160d4c1e0f3827103f14be613b827d1e2d42a60fb83a9a1520ea2592cb251706075c5534aaf970e2cc40eb8aae95e72bcc97c530588021422981c1d7159d324e2cc859b19254c0647185b2a5ff1cf497ec7570b654bee374926e95e74bec57981db16bd4bee0ee81d7174d4be65378a8303b22b6a97bc2931ba94bd62a386e90b3249ba979c30d07d94bc62009266a3ef162c8fb400f91e6015400752ef8fea2162976c09702ea423a975c1ad2301171620881610b894b4e969846aa5d30dbc5b352e78dd21cf2972c62b04454b8e0098098a5c3151491e52df815600aa96ec085005523a605588e8a5b71d8438d88fd0f654b6632384f2a5af491c25052d5814a09a226ec4d709ba2f52969c03f21c5466695c85a70f961d843cd860d035a0f0483c839b2332194c0f7853522da4b461fe858ca59f18543874437886e1cfa966c6430e9d4b2e1e5869b0f714b263aa87b50f721c0c963c62522354b1631286070bdd4b0e88d87b2979b1f145e64dd18a6214bc1dd8dd0a5830e0416252bf840608ea861c1ad0ece430a95ec63f0c8a17ba95dc21704714ae63e592b78ec2449a959c6530bdd4a863e791aea31306b419491818eda0e625e9c6470ea92f463df8bee979b1f0c5f84bcba0b223fe44c88328f9b1ef448a40d591fe1f343de80d51793158c48a4bc78d2e1a4c2f74b6b8c1e10623e6c0d50f9a05645b54bb5836203ac0e64b6b8f9a23fc06a859d0ac6145c4e2d1090c2627149508418938b16742b185170d0a11840ca47cd81aa23fc2b189150f9a035447f89c18ac6455a3e6c0d50f9a2dac0b888ff0ac627044e285a1214616ec8c08157032e2bf601d92628f9b2bf43e64a8b92561df23e6c7cd17a5248e283923b0929123e2cb848f2476141a3e6cbcd179223fc49185470f9a2f42491c0d511fe158c2d085bb0b2e2a2c5e584e3178e10045da852512462f4437486370a0e2efe8c48738976b035447f866f231e2ed40b585ad0b2e13dc49192b317a215cc37487150efa23043f44a8b88f216b42cb84f701aa23fc2b185a1151616ec25c866f037a06b45df84930ebe233445352b58ebe2332959c8ff01aa463c5da816b0ac616842dd84b90b5a165c27b892317a21c54464866f2563229c24949238f9a23fa401c80312452a2e0d081bc90fb21f449b48ff81aa23fc54592af8aba05642d285172212184c0ca808b08314a862d28bcf808a145a545c8ff01aa15740ac8bcf03324a8454552ad8eda1eea955c53908e54aa621384aea54f) (ReplayFast.packedGroup 6 0x17a42eb88bf292228aca4b8a2f12ba5262515ca2f12ba28aca4cc97303ae38a44cc4a2b8b42526451587d12405526651788bf12de075c4cb8e298fa22f22515ca2f1456526401381bf004203e42768ac1146e25840638e28945728bc45f895d0bbe175ca4d8649293e290c52094991455527e45f85d70bbe28bca4d864907f2524ca43895d292e296c4b98a3514a2075c31b8401133240b433989db02ae5222515c7bf1456527631b87d1209d525e51788bf0032009ca4b896f03ae265c0ab94890181525e5179499292d526e2af84e323c952661fc94930bd200a4374896703ae26440ab918f0b424c7419a8342a92f1efc3379487292b1f4482a4a2f917e521c4ae87d1145d524e2ab859d0a2952468ae870ea79f0fe48aec5570b3a49aa817c3f907f6157c274809508d928be1fc85e90bbe175c9c693270e1e19245178a5b14a2290c51a8637080240b481786bb0ce63e0c18b89da945f00640148027004228bc52093cf14561efc31b86e9209d28be337949122ba28bc51986e90f7e41528aec66f0802293c3df915ca9230fe4819902d0d820c647c2548f862e0fc2a46c71b0f9e4f82a45c3f9276952260ff8346a90f175c2f2895d0cf5473637491cca90b15a495051c18b4e058c38591c092bb1f2c4ae5483a06a3e1c3529036a8f708c41a3495d8b4e17942eb895d07e2055c0de858b0f360a6433f495d8ec225742d3879b1c3f17942eb906c92bb169c00c802712ba06f42c5879b01820a641f8495da90251b42eb85df0b4e480c324915b0a820fe40138021037e05040b187610f321b7c1f5895d128251ec4c88989079603dc4bd80c5131a100470f495da8da16b40b381d712ce25bc4ae9483233a2532a41c71506de0642a40d48112d6075c4ca548183b2076c4a0547f8b161e6aa3ec7610f3551ee4cb863713114e7e2c9939ea8f30fe41fd856708e10e461c8858ca8ef4ef414e54758ece1e6aa39c5a707fa13f4a38c1ad0ece1632a37cf6f1c220a9479653b58aba4ed2a35c76107fa13f42d381a70b1947a645688e0a2eb0fe41fd80930ace11b2526c7bd0bde0b1452687c328d645d48f48a24a2eb17bc8ba946d8e024ae28bad3a1079a26dc0ec899703b645d44b7546b94b628a438d946b0a6215a44cc81d9223e26eaa35c71b09fa00a41fd80210a7e1d54a3383eb07e20f1c0c0946982ae08dc0ca5467879a0faaa32c5a50a2d518e0ec8998a8c315a427e83fb0e3e05d429f545f83b2265aa2ec1db12b1516e0be836c949b17bc5268a20a8b305c429f4a4d8bde29341628a550f7a00a41f58a5990860f1c19a4a4d8bde0b1452a8843288e29341e585ef140e0b1452a87bd004e27ac136945b048e2964380939586823b66119874e94b309bc52c867d073e19c47994a4d8f7a0faa429c2ff1e250b163de83fd07f6009c01087c50f7e288452c93a1079a0f2c1e089b504da27ac4299459058a1a3c52384b7095e03dc09283f090a71f1451087bf14b24e841e589eb0042467411183cd136a1ef41fe83fb0d0e4df416280c3018a12c44b584e5147e28c418c93a1079627ac3b083f91db210048af8a4c858b1f1451087bf14b24e841e08a07079a26d40d1919d272a05ac1e589eb07561ef40e3882310a60fc417d82c5048e516e18989d2a8b30ff41fd80c3019612dc5235457936a075c4b55455890212c2a29d3c90cf619543d954518a8616ca8e6c599239a142a6e4c4d91b91513e2ce8516a89b0f5c924528b8c7a4a2aa25c6250cb617ba3c2c30328951dfe3bf85710f09512e33886caa447153491154498156197c9ec54478f7a0fc2a22c1d71525297e0ec81db14bd510e0ee8a72a883155438a8169227a0dbc48c886706b14bde05292f7077a4142a1fc01100360302a1ec0452877183c8715439957231a42698c5ea86f076c5335435873e29e2607c0c7181d50ce19b8398a86331fca17cb9703b22d0aa16c0a525ed50ae0f881ef073950a65779427a7a22d6282bc1e520ad509610b8068a84744141a8542183de09ac2f2802aa83f50641a8541d814a0992a0dc8310ffe01baa0cc7ff1061505e2ed867ea82b0df453c541383b2261aa08c05b00ae0bcaa07cb9108022e2a2e3c5c70645503641490d70571502e3268252a81331fc0ed8b96a80f0a643cd54059802031c54c54038e8e1c3aa00c43309d54ffe88293f0a7fb152c62e53fb8c021b4c37753f980a24fb29fbc34f04194fd60288210a7e7193c12953f180a60b0c9f653ef831a01ba9f6c621041d4fae05080f8a7d3014c30e820ea7cf02ac1cb53e580ae03e2977c2a525de0c129f1c33d03794f862b487548327064c21d45138682144c19f53df84e24f760189058a7b719641469114a5df4bbc12953d985ca09a29ebc07327ab226440053d387924cda24fc68f0992127a9e8c1d916794f3e51d8a3900554f3618883e686c314f43d987b50c5a0ba41b08222990f321c64b84d509a23232641c4d519054f2e25f84c51909320e26484db19054f26329867aa78f12bc25b812309e5321e26a84db190d47ae3e191eaa78b1194304803f083524b62b2892c88b714ec22d819692471514491474d8c0a18343a64137826e02a401553c38b2a16ca9bcc06126f14f062a8863725494efe0ac85a50aba145c8848613017202cc20c809324ea065a9dec0a504d94eee3218752a773))) (q (ReplayFast.packedGroup 6 0xe662cd839910d15476a8e873ca527029406040db81b64a4aa9fc25f0735188e0eb8a9c87332304ab980bd17cd0d662d290c72a7d0c96306870e813f0d5c1ad83250c4601e2007c16b075607141cc839b063a09141ac809f0c46003aac7c36f03ae0fc454e8a93071e563aacbcf391e2e09f47425595885e12daac9d0c70832146aac8c5a5218e146c18e804b0689563e1238f28ab1b16942c6558b83ae2b72ac4c4270915561e3748922ab0b0e7c1238f1eab07075c56a40f381e600aaac0c3c107d955fe2ea8334aafb169428d557b878241e2abcc32f005555de5979573160555d62bd8589037955c614e80c0937f26fc1215301848e3ce2593c52109392c6eab9839f048e55c257cc593163e2c6c57c8b27099e4c04ab9c75f1249432629790c8937f26fc04c4179835205e2a83d5071ea155c643e8388aadf0774577556d83b229aa492c39f124955ae3749542aad33ffc7a7827b207d559e1e09248aacb19d4249556382e24472a98c5972a6249baa62c1a7298a4182ab0c0e5214553160e880a1298936a61e68da8a4db11c4936846eaabf030c25b552f8b26133ca97555daa6a50f4237555b8a5e4922aacc727078e05d40ca83e704560db2aa9c1572aa5121e460908b0b36151c3748507090e232aaabc67529511a3626784010d1a16caaaac3cb07cd554e2ae92af02aa536c8485551878e553e18c83e6aa9b12cc25b842709e5552e3069549a7924c4433d55478eda36b41cd554586120fa290cd2192211121e243877ca433156490c5543918222a42cd867524a955061e081ad0eda0e6c0ab91d507ce0294956828b276d54fe025851aaa7b07ac19f43c387864f32a9dc3cb274154e621594e8aa6f0c641f8414982924762a9ac559232554ce1238388aa631b7c95c552f888a1252a96c203068d54ae10d8240a3eb02fc8fa526789a218dc9338525239554a6374922eaa4f1a3c99c92210d95549626c868f267248846e453398d1e4ce293dc011002603da8dbc55f09c6244a838d1b70e8139a681e8e690a0a409a2b8c57124f50f3e1e79070a3a30f748e8552389b219cc24a86cf121b22bc48655218f924582a8fc7392a3b0d9c3be551b95622cdc0eb8b8aaa33134426c8ab0aa2f3a4c3cf8f12aa2b3f0479283811f3d3b267ad900b04ee3b22a89c3d70eda542aa88c15724ed543e1cf93249a7b340469a86ab1a7954365cb8b4303ae2af2a85c1ad20fd542670b8def04ee37fa78dcf1b1e763e9c1c08fe69e375424799837b1e3554261c2837d1f45541e79287351eb5541655a8b3b03ae2e3aa81c3fb09fa14faa80c6730d9553fe5948b8503ae2aaaa7ec593229953ee27d85a30ec2416a05ac0b5017600aaa7cc891048553de16982cf0f7549d62989274843f037c10f94eaa9e70cbca7954f58a5614dc0cb54f382de04faa78c52b0a6e06628eac52f23a953be06f942588565092a76cf6f1ef2141472654eb885601a2a74c47308da539e30490e2a9cb06ac0d48157032a00eca6f54e38fb651327d9cf4f1f660e047ff54e1835207c419a85e921212b4626c84d5097e2b42465c4f70b2e232a2e7d33924421b32195c32b089105760ae929080f31f9c2e7407780ee000403c473b8e76147c3a148a389a218dc451522f8b2e151c31b8401245e1d0a95ac1a3256947362a391cca4270f7439381752425537e06081ff29bb0d1c19f86d70669268e0769086934326844d1802a937326e44dd802aa9b705cc0418196a9b306b46cb5243a48649e2834c3d520d1231e0e881d30afe231a284c4d10a110a8e15190eea9af166c2a685b311ba230445486e9294153562d281ad02c606f2846c4e5211914262cb8401089f15548a986371236248484590ab0a12061c22754cfa2e20104a675261897e11e4337863724c1534e8b292f4a9a3157c27185baa63f01fc215846f08e21394295931ea4cf165c8a9840124ce246aa67c76721020e6c13080c0a1870f3c86154cd8dbe5322930c5510b361ba420092a51156123224dc42108f213dc2cb84010892227445888cd09361d6493054c98b425322a65c4e7299614b42dd54cb81ce1a6c25a50ada212513c36f83ff0e8642b422454c98aae058c88454c78b2e4c12a62c17b026a00aaa61c3ff29254c962cd9324a62702ac9894c9b8a8a326a468c54b11a146b62bd91ac9147151445151cb8a8a472aa5bc555296d4f2e26493caa8a317dc0fb445b8a5a116a99ec3d926791e7e138879e96b710dc5ad513d8aaa44f2999c5a126654f662c8945086c301941b0419380b2064a9dbc65f276d462605593d883f30f4c8c441e383c607e21c7c1ef071d093e146824e88eb0b7c23a544f8aae513aa60c56322b5438619890e0a6df12d4259842f26dd52fe8a684db11c252f648486ce891713ec24551258dd2449428354bb8b1a46b605691ac920311e4480490b88f2166c48554b9868e0cfc36b870ea96f1c541b7873ea96b06cc0e654b387f249ae2d2926aa96328a43e08a248fe713f41fd85690fe54cde0d39336a95f07644ce54ad896e13aaa55c7d50e021e5a70fc7611c3d52a67a48f8904e63fe270fce1f0b4e529e3e5879aa94b055c94854a3a932276c3398a42a6034c0449a54a18b364952a4fc55b26e9526633786711395525e0d683c1230152460ab90a4a76b1ba482a4a2f8b4a4ed2515c95d07f2) (q (ReplayFast.packedGroup 6 0x28407b55c38b4a56d628d90c72b5e49a2ad2c0df042e414417755a38bb2179c33f5457a8ae265290cc5a502c64862890d5bb2241564e217853eab07071424e51338aae44cc8ee944e923b118448e8418aab706e42c6551f82c61c4ca5ec5572266513ca4bc61324d144860b19120a82b0e047945321816209b296ec5d526414aee13e8eca8adf1964135449580fa4aea248c4910ade1252890c5a5005a44845b092dd2b1602f45f78673262e049c8ca83f12b4a30e298bd5cf1ca94b762d2912116c21a0405e958aa42b1f2ca3e51218e1648623f7d58b16c10e66297853106d50e1e8af85a50f1a56bcac9402d805a1fbcaed83990b420e1c7edc7d10782556c2de43879fb64ddc7f086e90cde166c1c382fb22421cd490a8a6b2aee1364a5e8932a42b1ba43e8900d03ae572a890c7d11fbd0e1e37486df0cde0f9c1d591210e6a0e1c5358b2f282a2c0a1c3c66f262e0e1c0eb8a90a2433d9c7e095cb03ae0c0c5814fe18632571a1c3c1a30ebe166c1cf9573200224ac0c688771b720e1c11a831d06813f6e36f87730e561a04ad68313016e3f841f3439987321fbcaed86e916b2314418c958298a30f041f34c35817a1a021ccc7ef0dd2576c5ac9583005a19bcaed87ef0dd22d6436f8167242a4b74628814106320f9c8ca83ab07961eacada8c3518263f6c1cc8f670e2a448296ec3f11fbe0c64ae152158ee61a04ad6831303fe0d049d49195878e0f9a7b4c45f24291fbe01695db0fde19bc7b494950ee64ddc3404fe182a2057c0ff834103e24ea41ae82390476181433d85db0bca4b743244fb78a8e46527b4c7730e560ccc192887106760cf4a4b866f0fa20fc4819900d1f6e3b2c189830d0072180c1a88267105e3d74441827707020e82718c1ad0eda0e6a3f7d5db005a19bc0a0859b0ee61fbca8f8f690d023f7471883c7078256d2718d00b1fba06fc1f3902306320c340e28e311fc206b43b6839b01564edc07b87bb00c21c9c77f834f16493f86ae195a29ed310dc18983e7078e0f043d595b51ed23f84355873b1236422c46091950efa1d7c628551f8ee60fc499890548fdf576c016866f02821dcc0df872b064a21c419d87ef2bba0f1c1e095b51fbe0f94a8f55dd87ce4bac189830d04ce3e7e78d8a788fdf02f418c83f107ce1eac1e383c107964ef4ada8fc11f3e3d9c7ed8f25054e1fbaadad5b52bba1d7c8e68c34abbb56d41b7875f239a2d62aedc16300595766252858cabaf088c11d55d58072180c205889710620d42ae9c6050c9257462ed867aab972a441cf8aaca6ef1f446f7c31307e1264e3bd9048805b00b49bb85a1037a06ac1a380432b8e0a54060812b0fa216fa43ac29b0d0121c62e985e30e1d00b69bb85a10e56264c3b981bd035606a4192931d005a571a413c7d107d500b63b981bf0e560c64189830d018200440168043007603dca5c9285067e08fc2ea85f1066a0d241ae866f2b96573c1b8887110ea20ac41383511ade37bc08281e0ab9f06240c68d60ab9b062472e55cb9f92071470755c78fa20fc2ad3c2970d01505618195a6a6ef19bc4c9877326ee50541f891171fbe39b482a81890dd22d62a0ac66f0ee61cac1928fdf1cda0fc41f5900d03120c4c1e095a2a6ef4ddca0a95c7263a0f049b983e7014a0a2c06095c980860d1aae3c9930cde4ddca0a95c72b922d64374900b2a3e568c14a8346ab9357243749582ab93570c7ee55c78ee61a0414d8346a82b1cac3b993771326505498e83c125d64dcc1f3833905160294a5c85d3061a09a2a0ac72b0ee60c9436f866f0b36547c17d83e5282a2cc43af877d12662134189830d160a568c58b95c5848e0a1aa0ac72b0ee60c9433781bf282a570e0df8a7903ae06243af91cd15a9505672a9415007657061459292aa3f19bc21b859b0b5a06fc1f383ab07960f1c3d5951f2b6a570459281a30ebe2d645368b1702d6121c062881f038d547e7b38fdb14f22c94355875f0e2a547aae0c1bf06de2c92adfc61324fd0c96ad68324a6ef54dc9bb95bd8782553a9bbc773017a1a0433780b306320f9c9bb83cb2b4a568c5828b1705fe3dd24c9c9932b771f449c655b98b3612548e7877cab6f1c9c3dc55b596620dbc60f4a8b8ebe4ad45454f6b9ed63f8c3558fd8ab6742e4052858d2b631dac13555af8c1a183c28d55ad8baa178c33d55a7873e3dd24c9c66f132616943b9935d037a569ca6fd4df2b570f1cad4c31307cd50567e08fc9282a3c92a6fc0bf035606a4a6f55a78b4a486437e870d037a06ac0d4858b26ba06fc34080c10022005c00c8043179e171419f852f0a6213cc19a83c707ce1eec1b694f7178e03dc5608e25038a407272ace55030e36aa4c9c0b9132653248ae87130e1a10624c9c773017a1a042d2931d0cde264c736900d2b4606247ef55a3960a2d561cf8b3093271dcc33785a5037a16240d080b9017a1a0498e859b0b5a486438686fd2b4626544c98b0516624784a87839f0ebe24ac68c88cd08f22d545e380e12b29568e3b9866f0b4a02cc05e8681263a568c1b7954f26ef0f1c1e58c1f177209949bb8bf6ab4b0dbcad1ce55030e36ac093812907ce3d9c7e887ab0d623f6a95ac5ad256956862158472ab3f1b7c987559d8cb2099a53bc1dd14ed566e25e9386ab332304a98c0bd2aed21a61b785550e2a075c56e953115a9) (ReplayFast.packedGroup 6 0x37c10b830f20a20bca1adcc2d0e2a28745108aa721de02f42c481a901720354015867301be0e1c63b85090aee317c45388ab00fe219c46b835b227a082431a830f224222449a79424870f0e1c8e045778b2e142462f908d18e211e425f8492880b287451085a70aaa027c61687150ec22a9c202814102c6057c0a88c770056165c2bb926e880b287451085a70aaa027c6168761154e43bc05e81a901720354015867301be10142bbc6df0f3a0c3cad244058e2a1d84621855520ce246448d886721160d6c1ab8209080a1e748288f3c880b1d845108a1d0e161c2437d8c7722ee437c987878d05ee061c0938dc6813f1d841ee8727013e1eec343869b18e211e425f935d245109260168249037e0f8c6028555001e070c62181d715724bec13782472bc909260168c050aaa003c0e18c430346059c0eb8ab9248e31c497d8a1d14421d845538c051886169c2aa826f048e099412482ff0ce610140a0816302be054463b87050056165c070842f0aee1b7c3cc87ab096a12dc25c84e508ee48f462f4577a45e317c03f8573843653aa202caa702f243bc2c480b90056038421784b727461eac78b424984de57920e1c02d1886169c5108a1d075638a41d78761185a1c9c3dd86870d3631c423c84bf013e48a4333879d02871c2437d90de813f1d8439387bb0d3631c434385a71442287431a863718be08541b683650a6214ec19690df0e12080c3ce93670c1e13bc235400f805a31fc2bb8c2d001e00b41248c430e2a166c50f8a1b02ce15542d681d729aa2ae463b84f70dd24bd4892814320ce101448c80bd10ce232406a86752a3a1d6c3ae809e801f00b463f8577185a092462181ad0b36288450e872b07560ecc602876d2a264baca71839b01aa0cc439282630cea17bc2f8800e828b1c34862400f8eda06b438a8a1f1436059c2aa85ad0386535463b84f70dd24bd40a190672a3a051448c89210ae61d6c3ae8867001e2322124c7150b3600b450f8a1b02ce15540d1875f075e575c06a839f0cea55cc9a1892b12621b9c370881d10ce21dc46b81c706b60e2489e861d049223cc41f90ae8aef07e40168c7f2bd600b4af4802d18fe310c0eb8ab90ebe068c2cd85550b5a1cacab98935124a1c9c1ee95ed0aee1f6c6954925805a31fc621892512361d7c0d1859b0b5a1cac1d587272bda15dc27b852318ee1cf43a081630dbe431c31b8c5eabdb11e4638869b0fb61ee2af5c02d1886068c7148c05163657a606a95d7805a574258dc75f0b362c6a492c75f0b3600b4460892525f557460eb80bd1571571e05e93acaaff12fc0659338a9cb1c1410d807d01c210bc0345247897e032c0e39247267152863cd87990df241aaa03c397264206ac2c65367861e12fc23c935d224248a63639229120e14949b3535d8ce64bee05e80d4916f22dc46151b58e7646d436351218c6a18dc11e809518bd38a662183b11809093e0eb8ab8805b00b4714824ea16319bca504c9d8ba25742646c5d70bbe1922645c3fd09020532416c239105a090a127c02d049e21c60ab87cb10e1321e0ab929129c921c61f885a7032a06f4a78803b024e162ca039238849f00b40ab887107e2453c9ae824f0e5608c4aa09559224121c6127802d0e5621c40ab914f00d65504aac957f07ce1eac645834710ea055c9489511046a323464384f30c6e520a645cc9d0dbe54442cb8547191a321c200863723c53126050851296af1c5497d4871849e00b43958157229e5504aac957f07ce1eac1e5887106860d1c43a8b5703e219bc01d9291046a0304011802701420cd42ea90e3012e13cc858936f19162b4473448718e56055c8a7957f16ae1cac19288710cde00ec0ab8267252203040119121046a025c27990b117ae3124ae78c0aaaff4d741189120a6bb049c01d802306260302890d4b92afe0cfa5abc08103fe52e494285d12bad2d2e0ba836c890f16b40d1875f090d2cd614686808a27015c07b424f805a05649ae85a529161574517824f255e00b2127c5c529b605548cd955329c207ac289402d849e1684016915b0fae14bc95c87610f361ecc3068aa98ca637bc33f449b863230e2016c02d2242093c55485a116ba151c2cb87d10b7e16f490184b90a5e2d2cab3863708022cd40d1849b16ae4ccc53895231bde2c22a91c3032a45126e20085ad0842126c22483cb113a2c64458868f01961282554cfe11552456c2af85a10fae16fc276852f18720c4c95c87610f361ecc30686930cfd2aa67f085a12b8e1f442df920309720bec18983eb078e075c2aa8ac7152e2aa431b86730e2a0dbc83854f988c2117ca7c55e78f6602f447e51bb8c6e46eaaf0c65904d9563e0c4818d1145537e20b8415009600fc3048242a23304ac2df4e01a762105261cc7d707e12a9e00d81ab23b121a633986ce849f21a4af08c390b4e06fc8cc87cb27421d84598879b0796093c58b8319062629b458280c5048e380467a80a1223248e2434cc392a7630e48cc95e72bc230e40169121037e4e841f281d714f2467455388690282563ca6f90eeabcf0c64af055e5a83a3c82af1c06b0231490e0a086df2485578661c87cb07e1577e272850cabbb06a419a55db814a09aaae7c2470ce6214a61cc02d16c230e4ac553aba7560d0261cc319232a0f9c61c836f0796306405e868117de19cc17f8f66ab97))))) (q (q (q (ReplayFast.packedGroup 6 0x169c3b981030ec213cc31b880d2a461b7c37580d50f3a420433c8414926f003ca8891b690a3214449b51b7805a31fc2cd90b5001e317c26992af236d46ee40e816b03460ebc95a81c708ee557a8dbcc7708021ba489ec6371019448639383d3255920362a8880ca16b42d40168ab8a20f28bc1fc93bea18742448b150b5a94a003a08cc42709ca53a2007c02d0232003a846c0c5211942ae38486fb0bdd42360638b128233046422785a10f9242349018b36a11b113c85581190f92168459e84330ec21cac3cc879b1c02183484691baa15748ac08c508d90721922840cfed03fe42a47594f3d817a3cf2593c215047924ce2af84e30b7122b63338492901b141c461908b2156246c88347858eda551c1cd848f8cc6120a224c8a10891046622785a11686166c4818a670cde430c4568b3d09ee1ba408c80d512662cec23c80c71516286c59495131619046637485470abe136418190b5224222cc40689050c6a1e14343913d29a22cec063848f093a04641ff924e915b430c2278b430cde240c53384d90b3622b406a8933167611e40638a1b161a2c9ca898b28964f420449588b1164e4ad2499d49b218522b626c859b089e42d448287850d0e44f43a088ad1266543c846513d88ee11e459d84e32551430e2278b430cde240c53384d921862cda890c66f09b20c0c85a89050d9d430e4909587167942d645486752a8655ac24886df29862cf2481c44f1686166c2d08713166e19bc4818b0d29962cec9308b3d20e24204846d4d5165142063af94cd0ef941c623c84d11fa324d445784929207113c3898b3709a218dc5a1866f0b3602f406a82ff0d9e240c48288b12afe2cec273868525e22cf279ec7c922461db42d0879b0c1a19fc92286531c5314d43d94dad8cde19cc54b4d2b8ba21a725abc55f084e138c236486d87f642d2227c44f16ae21b2661c8a9118249525abc5a10eda157c38981ad037e075ca6881bd22ae16ec55e95050282010425c859b0cde11e424988a7115622c4423957f1f6e2a6455b951309f648e250fc76707364204131867e943713641809526924b0ffc24848a5808a11b2436c44f124207e4436892506de2a8c61588a518492496227886d2a3224840df951b035a15542d0892522ca286a436c1f9035a24842d080bd037a03540a0886d06de30acac78c2490db155444f886d18c63174612859b16ad21b633985550b4218dc268926718f630ac2cd8715227a41c448d82ff1152300c43684929437165c31b93052396422c292891b22a50f3e10a83ce924b075c55b492182c652f2483d1c5294122e627184270abe4b4c8db48a589b2165c2aa88b8889f113c2d088a524561f2444f920303ae06240c68ab111462ada45cc4010c6e01b4a9188a323c603540a086df2911229622785a10f921d8491591270dbe227c0eb9203156e48bc558489f8f921d8489387090b421e6c48a852f2bcd1d7639383dd0f75148e05b8704889f148c227474189b219cc249444f8aaa16840df950d0e26318ca8f8c7b0b2e1004268958f0c6e113c2928449113e228405e88a9120e035433986cf091a0bfc23c8c09299631d239dc75f0b362adc39d86e9108e24c4337877c8e77166c55b8ab10dd245fa373c7270f65148e0df81d70eba148c0c486e729fe2adc3af866f23991b9e2d0871325f606340c485550cea1b9c8e6875f2b1e30ea373c67518823174a8784d10c6e24d449988a5121246e43678c6f05fe532c6014523837e075c3ae859b0b42148ca7f8ab709ee1ba437394d12a0a19bc23c8a8a8dcf2adca94951a8a47168438980bd0e82166c2aa80d50d0219d4a87839f126a23142918c5d09ee1ba42838a8b0dce12142738fd08a471d04a878933121224c446b892b0cea166c39d86e909a218dc8a986cf0a460bfc95a8c0310db11e4a658c6e8e7718dc39d475d8d0a4574a6484b907fe1b7ca8f94ff0ebe19bcadc4741988254a461d46e78b364d0c3bf85231262235c3a186e708f22a2c31b8c3a8dcf18dc62d46e184e23aba2bbcdad033d003e016800f167d1016302864886b71b7cac8414582c60512127c3470c1a52e20e1c6e90f01003e016800f06de30b40e1824f005a08545108a1d07ba1c9c1ad836c8387070c016800f06de30b4202824f005a288450e8767035a0ca41ce85a7154e02f48ec835b033e086c29a836a880b00b460281c3001e0dbc6168167188638a40d1924718e2310c6028a21143a06240eb818d15722a9c202815f02a21426a72802a880b05e405e80b901aa0994015824700fa35620e1c02d001e0dbc61681f90386003a1adc0b301721c120e1c02d18fe57ac621875f0b360dbc616872b0312574406a86752ae647344958c7702c60f7439395ed0fb6330c95a409f842e08f2007c00f013e1d9c0d6802d0b4e288450e855503ae57448b894d5157205040598c7723b2165c0e190c3185a1c5493786df20ee50f41eb839b0a12098c62f867f0493181498f41c3805a535463b8597143a28840d681d7157247648b881410ece169c0b38555180a07e46168715076649bc36f9077285a0e7418e850906ae317c436886700fe22e448c957f0e8231c431a84e52ab9027e1248555001e070c2d3802d144228740b381d715722a9c3b0809f185a1c54202835b0282058c0af815118ee00ac2cb926f0dbe1e643ce87ab070f) (ReplayFast.packedGroup 6 0x1c2cae191c082bb15040ae94a5168505762a085ad034205743a18b3918ce158c27b86e90a8e1c4c62c8637089a309c0b587150e722464464842118ca139c8f2444d8c6e158c0ba91e50ac612e4273844d18c921e621084bb089505762a0874302ba2ce23a1c1a10b5e003a39ec4bf18e11c36307860d0a29105634784148a8315040ec8c7f0306240c6364389898a108406583888a83060c0d087430a821c341b788788e1b07640d081830e8615040d685a10e1a1cf4a69871510f307e443c474383b20684389800f18b218dc386873d0dd215543af88f112361d0c0c4887d239923c63af86e90b3223043c0839f25f51c360d0868509ce13a425c859d0aae07642aa800f18b2319431b842111e206842ce85570d0a06240c694c922ba058c05e887d0e1a24743408d6091e3058c856487d8ce24bea43cc903184d1cf60078c668a83240c61e447583b22ce221ac5db0cf90686a5281a0883f16542a683c38cde13542d98cc311b90e9e2f3867c87130ec434792d6862f0e7c3c141a1883e068418b95bd16710c5e0d095bd020642d40d094d5083e48ac59e41a1883e0c5c5a8841f062e2ce42ca81a086b7018c1d341a183420e241ad41a183420e261e593cc86b702f45968b1116022d3c0d1875f0762091c1cf86e906b506860b185a5017a06f40d08b2d16224864580875f0762091c36f839f06b70e2443e8780862f107c1ad81030b3642d42a6847509aa19bc2d994d711b62374470881d1152230448483c3165e55dc0d1875f062e1df48ca83e70e6a2c8c1d583cb0d9e1b1c0b581c705622c5220fc35b06de21e491781d92aa230c21e1d0b124310d6e2d6835b07861504a6a843711e22d444c58b39131a2d3c2ca81f909ee1ba4590871502d6449439e848107fe246425c88c9017202cc20f8435168a0f0423692eb00fe55e2478c54129aa0f0c8e34541878615045a8835b078615044788af9078615046e848f182c6431405e86df16a2493c478454187860d6c081859b216a153426a866f0b66535c46e88a9118254c40b190b1218911d65948103216a15342cd80bd01aa55cc49a88e327010f0e0b383c329aa21e491781d919221ba40fc8c310e2a419c48c886707824bac18e835707664f3460643c390f2076405e925486b714b4297835b078611d42a081ad247a2c845a88b4f16721c542ca86e925ea12040a084b9017a4c742bd857d07824ab41cd84c90cbe46242588b4ca47b0d6c1e184750a82471e08190b5238e48ae26a866f29ad471eade8b3c8a8315045a88af9969e1ba4478c0bd165a2c84580875f0e2a0e7c47845418a82040c2cd90b509aa19bc2d994d72b32237223ac3c30e560d6c2b585310a5e2be40d6887903b231a451e8a3f238e050405e931d0afa02e405983c125d64ab41cd832f0cbe462423a802b00fe53aa57cc3c306b621e40ec8af8a38f30c498a8c9095f302f46188c4d19222f7c3af85990dd20e7c8e39066878707e41e18af91ba302f49274af987860d6c2a081030b3642d457c84d50cde46542d994d7062e2374460957695f3040c85a8b29167a121e24388dd09aa4f621e1c3c31ba221e491743c390f248bc1e180bd247921e608181d921690d6e2a0810329aa058c2d28559017a48ac57c9261037a06845a88b2d16022c843af839f0e2a05ac1d788f106b621e2930c1030a82156405e922b15f253540ec9255989a2f7c1cf8bdf0d0219c47e04af98b4a058ca6a859b216a076457c871509aa19bc9cf85b30dbe237428d88a9124948f6059826503b231345ef9585181948ae05e855929aa1504915923d249f2ce45968b01078e0e7c1e18fb907622c4291ed551245f0764634522ba9aa040c2cd90b503b248bc26785b324562372917c0bd166e2cac57f83c7073e19d41f391171f8148ae46088a924321354858c6df216148a602b802aa443151c97351d98dd200b28ddc00f16a12b3e15e8256958f2b645638401159d06d60da94f28117022c0ad8194902320440a351b78b424c7289ed05b090543de0a092f4a0e3018407b48b7880222dc7dbc4bb252d1d7686f875c942f085439383dd06d927160d6815490cb16647db444d8b3210842a88199033a05040358fb710ca113239dc8b509411b362ca84818a9a4bfa20ac6cd24421282016c4d12279003e0078415005a158c0ac8a2f0b422712016c415001e2704016873b001e10542d094d91882158c2dd8c7b0b36544462e866f0902139c05e8c6f01aa41c4a87448182ae285c50c85630b4216ec5e484ed22824a9ca7881950a7605bc8fa808b0056120491c80a10f4612da840c1ad299d22de45b908095171004840473b801e055c948800f082a1684a6c8a8b17921f242a38503005a2af455595110e752a2e20a800f17921f242cb85630b4200b454586e902ae28a4513951118c6100431b952301aa4a9c8fa4a8ba1ee040c20a800f17921f242cb84f70ac616842dd84b9005a055ca6c8199032a53c429d8173236e19bc89e91d92a2213b461d8a0d141e1d7c545808b0efa11dc848892b0b1a1e8c8dd51b7a27a46da8ecc59709ee30746128a8b29a211e4614513d8b2e100489e51b7aa22318a87bc415231e003a840c5470b2e141a3c2c7850b1924de1479292901b09bc91c4415801e544420a44d38c6a49b220ac937001e00b485a8c5f21ee31dc200859709a6)) (q (ReplayFast.packedGroup 6 0x198486094a70e1223f254dca9115361efc56b4a9b956e1e046eb4a918f022b5455b8a91117e2b5a548ca9114fe2b2c3c0800e95232adc3c0932f15a91e065568ab70f024e8492f8ad90f7a1f3c2ca8ad70a9a2a6c5488317126a238c9c18aca95372adc189878107ce2ada3c0cab7079a29fc1e58a9b07564a843c0956ca5432adc3e187c515b251b456b525f87d62ada88fc3cd034e497c0de8b1b82be531209bc3cd02e2482c0e9911f0a5e04da2a5c54b099e543c561c835270d2a963e787b925421ed43aa86990c0e446a3c0cab70f02558c53f4781954a2adc8a7803b02ae1e0414f896712ca2b0c05b8b1b005605e418981ff29724a142e894cc963702048a74ac3955a068c3c08ad915222c6c5654aa5a29e00ec0ab878115b22ab44b389650ad255e4420816f00b229fc01581a3159602dc58d8a908f032adca608ad51596164c3c08ad7233a4ae455286df0e2a1d5c56147818f022adaa99c75f073e54caac8c1f50b16460aac7d15907b21db429b95878a7a5094a5d87ba8f03210c556948523622b643c08dd7917e2b523c0c5950ebe1b7c3e18dd70f0224d4471914d158754445614dd792ce25941cf8a912af202fc05b8dd6ab0b05c4abcc157216d423e0be9060810705cc041908eaaef403475782791e7155ce38186050e9d4a7e25e9387253e236a876c269077a09aa2dbc12b05b24cec25385b726aa13b43d390eca217442c43f556b8e361ee2aafc60908355566244843f08115546137867eaa8f52c451053ffa7fe0d42a9ec6af0d8a1aec81d4e67807200d473343238da60c8a300c601006a0d42a69c03329a601ca424c09d0572033c4058848aa6317dc1a854c7869a531aa94c20f000e094aa91c17d270254762c581d4a2cf13a48b3551b87924c8aa8cc3cd2741543602b9354aa0b069c8b155018b8a554aa7fc76129761ecaa79c133028d53c6a71926da4da13caa1bcae7286e2cfaa77cdbf088a3fd2a75c02700320302a72c025002e0302a71c5650ac213caa70c0391056224c0f186730811536e23f84b6a9af1aac35b905297571f0c5d554d3a832078a97ec54d25f9533e055826ca99b090c11d94cb80b6088aa63d0d910364fd42e583228eaf153431b914d0eae1ce209bc19d0332015c01e8136a98702ac13254bf834605ac1d781c6a97b17d482b8409112620da3c2c76d0f092d960d9876d222251241cd4afd82e2453c851811b15f92a1e5d98a8716c952863de85a70e021e642c591628dd7162c0d486ea8b8315842e0549b895e12cc21780f6a8eb15a43a8542b80a60aac1075425834e0742330c7610b3e1f243cc42678cc2099a9e6c5a728e94efe0b8908ea53f16ac2c9929ea7031c9c3dd53718eda1eca9b3c44508112bde3318268950f2a1c0ec8af6950f076ca528a86a6bb458c0ab808b032a0204848522fa45e0d0a99cc1572ab11d763e18c088c83446c3ae463b8c8218ec88d5321803e009407b531f8b2a1f0c18b530f812a53ba982c4bf26714bfe0d694e0a35b16248d6514b8a86452a978c545298d4b9e2b394da910b198c99046d186ba0b6c1c586d1110a09b20c8c55303214a36266928c8d13151434452458b4e4912557c54d155d478605c91e0a5a705dc9b852a58aa24a928f1c54523c50b162ef82c4a48314b49204c11818e031460852d187ae4ab2967d28b04854a5e10c8240a4fb1f0c6404adf8f862b7a43cc4db10f112561878494a4df008401383fb01ee12c2930c09724c12eb63088bac8ae313542b84b2d808a2cb2933c043126d49862b3934f033549561d88c1ca49f1db40d6839b0aee4eb429a92aca48713f4968523d8b2a1e0a917d2cf067d471e26d84e1156146a631b86c6a343344c13b8ce4a323402c79b82751ef146260f8953ca297164428351258a0213fc19a43178ebe19c418b4aed812e2bb285acfc71fbe09ec79450b19ffe1dec81f40f3843208ea076c0ed01e523de44988f690d30c0c43450ad860654020bcc15102f13cf633883030d9d35863748738977f0f5c8bb4b238e4e0f1c3dc4b218e16058cae18796930b0c3c8c849818c6e52fa478cbbf0a1521e62648c5a8dd714dc0b9914a8d1705640ca461f8a5e49f2212c8b5114221e2124d4a502b9087e26d84d518b105760ae87610b4e087c2d787130f92455c4788f3d001e16fc99991270a5e0eac61e8b391426284462c84b918ca1c2437d87b30346059c210868721be4b5c0658bfe843f287c23a8d610866287c0ae81a1086e169c3b080b9165a16b426a938711b6237c47088b111ae24240ec8987130626144c08b3d02922a9c27b804d164618d410f8b1d02d61c5439c88c90dbe1b8c375879d0cce1b1c343861f04922c34abf868b084909260d08387049245c210fc01d1306261c04a821f0a122c826e8c1f103d60cfc1a081412b3d358650f815d034210dc23a815d0342164c26a938711ba22a484581d9166e2cf401694c70802490a596d0e3287646a2591c095269e11bca7784e516432c34abf8b3a962b076459b4af9835a50aa057c577015e09a250fc00f18d1262e018891d8bfa0d423cac839080a41bc3ca4903843601a20dac14f036923c68ab852f2a41092605981ad0b4e1d9c1eb92eb07360cec1319077143e50f4124487d82ca431a10fc17f043d1d0e0f881ef0729150638591a0889b1a1ca8041a182c6) (q (ReplayFast.packedGroup 6 0x584602081bc955b1ef406a89150a5e2ab2b07c1d715292f465e68bd117d9218e15a8053215e0334193c80b107900360f38257108a218c476800d064d526ea4d80fcac1b1d842c6560b8c1249a23eec1e7013a013c3ee54c786f20cd2a5ec445006619cca5e5097806e425a099c133298d58261a48334886b118421a8098ac0f011420c90c721c558163ff8074ac0700fc5b553f58c3a4fd247dc63911f601d2b00c5e30d0557fe2198098abfb1a0433f85a70eca416aafdd08923ad57e62b2871f17a557de301840b11fe078a45ec8bd25e147f607191fcabeb398c29f55f38e4e0db2af8c569033957be33a8490aacb11e4ab255ed99f233dc1a68cd29a731a9435b8d38917b22f44588fb6abd71c6c9245587a2b20f643b69586abd31c6c92554d98c8e5362af3c71b226157961e58569154932ae2d381ad19564f32aecc7010ec21f1c89355d782c6431232ec65d090557462b28754ab7315948e955a582ee475aacfcf0907ca3ce2accc16f216d55b693a819caa7f1ef45e455298a7211b2a6cc56508e553160f881ed06c94d9e2fa9366a95706cc3b683d90735172e2e5821090ff188432782b72a51172686c90d7215e172443f4e1d9e623bb415a8e149a9f388c6a784451c39529e7a084451b0951ee2228eb2a8db181433d5469a0223ce415b8ef2a77f0f8407a87bb0b0e162c25b853b03a9053e0b7814f216d49f63e2927ca70f05cc93252db81aa1ef4a55957325b54d162008490a5af165c33792210dd2330c48d441581921052957cabb0602301a8c7c7ab05e5321e2d094d9231e055c64381bca4bf0f849065163820a366a3f6c34d0fd944f653d800f156502b605680faa187166cab24ad78f46416c56b858ca0cb069c4d489a72121413e63c8fe588023182706d13d0b19326e05481a701f110d695784168863174421a405d88b201742184c1383da07bc1794c0b97f22de41d78bf486ab0e14159835517e52ece5d990a307c52ece0ba817107c52b5e84984a309052b560e495d893d306b41c985768db31b643cfd0651fee1a7c7fc46d99ff6400c35a90088c6304740e646238c46205c3cf8f088c473a2475582751ced020e56b86230c62305c36c8b1706f20d2404186f715b21cfeabc816f066918c63188b170db30f3456a86d88c6318c41e68b7c8c6318c431b9511181518c61e38bf70e2a05ac31880830dbe0eac4f589e91326304c2a3873f1232219c1ab831d15b3055c8a78231067d264e2ae8159145e05542d28195033200fc37546318c621b6618c8a9c8c6318c458b836f1c1918c631886d916fa18dc60586db812e4efa36cc6310c6e2b64605463186261b643188b168db30dbc311463197662b5c1f2863118321efc1cf9469200d18c604589eb13d2055c0ca80812185188e1e38bf681070c4c04143bb9326413a041c3e50c621d3c60b8bb301060eec64d8319153a1b6c31b8c0b15b21b643118b7c95b3075ca888b168c472ecc1df8bfb15b2195433f43bb87ca18c43a78c170776375a041c3e50c621d3c60b80830baa184464d86231bad326e3cb8c1919363f1c7f2877b1fbd326e3cb8c1919360e7c56bc3c117f518c61198083868218c40418ad706262eca706cbf7078a2b52041c63107ca020c3a78c171baf375c39b87332009375e8098735200d020e318834707ca020c11b8dbf031a055c58b40838682020c1a3813925ae1efc8b1463187ca375c7e38c9b0532375c1f28fc70682020c31886d9182d18c664d8fc524be3efc3028631183219f43df86550ca647cc60b4c9b99363f1236cc3e50db23f1a6ebc34101060d1c1f28e0d06262ecc6eb877725af3064950c3c1233a4ea2318c9eb13d218c292fc6350e621d3c60b4dd79d4209dc1418f291bae3f7a8f1cbcb081138361a08e9f062638328b1ca59182d38365d9827705063c9c7ee8dd78716567256bc0830c470f941dd8c170e9e27ac4f48623183218c689387652515188e1f283bb182e0e7c5fd83bf16fa451431143bb87762fdc1b78b1702ae51ec8a743bb87ca0f141dd8b7d17f62b641cf858b1832458c311cb170632188a041c3e506262ecc31880828db73f6436cc7bf25723062318c6d70db60cc456c8bfa81071b6c36c86d70c62020c60b83e51f8e3f143988ad71f7d326e3cb8fc10eea306256bc3e51f8e0c6411b8a9d1b4e1efc0828113183238347de951923161eca041c32d17ee18c460b86d70bba0f941b78b1715ae020c6058637200a1ccc8034083810649dc04b8223066e08fa56bcc1706de51a458b46318dae1b641f287510c621d3ca3a8565182618d458b8c0b15ae0d1c0a08319153a01b464d8c0c95b30e7c8938c1895af0f9476c4ad583ae2df2565c02b036e54fa55bc40123c52a6e21084c7018e4b5a53fc4ad01f91fb61ba87ed064523de01785f3088a141420588f70c7129ae5358ebb0bf63aca535c6030bfa409a4b3c171296925963b085a7034e455c3e4852b0a5e14c43d994bb21451e063c08ab707822adc4b283ea877b0ef497949658f022adcaa0896515962b524b2c781156e29ac4b3896503b229fc1df81b315352b2e3e88ab6953750949a29139039e02840bd802b017e2d92548c30907cd1e0655b878115aa1f446f7878115aa2adc54d8ad91522456a556c59f15592a463c08ad50a5e2adc54d8ad90b3e2a443de8aad8ec2) (ReplayFast.packedGroup 6 0x15a46bb83c9144225644f991ef148b076c4d4494d812e191ca3c43c99aee0f24a3089fa8793529400c8029004e00841e49461129a076c90689a0946f1f3cab543c9803200a4013802128c225340ed89a102e20f2250ad585135127de23c89f48fe705c43f949af8e021d3a212c4010a9222f47db81870849263e278813c92c71db42d081ad2485064650a81912542292a0c8c19129aa06444b18a4723b2292451b8a450dd21dcc2f485d70e1e1794628867b09aa19bc81e812b09dd258e72a8191a542292c8ec8a4912c627dc38a80290bd20cd4516898f06de4b1c0c889af24ae291487b92b08323476401485e912c60cd49508a2d131e06440ec8a46a58f4a8452591d914921f045238191265e26ba958d2a123b217a44b18029066a48ba516c3f90bd228bc0ab922e83234a8452591d914920fe48ae8a450dd217a42d0896313ee05ac2d6871500520cd464387d1131e480c1b78a2d0322050491752a192ba54644d7496392c6263c9508a47216607644d74963a542258c52352a1a16628ac4d74963a94a42cc4b189aea51b48341e4d0a3079203ea8ecd1d9135e48063e79466a3b322fc8ec51ef8e3e05f4a81496383b6258a8ecca4703b2076c4c794a512c546663c6867aa2f7160c29f4215842a0c6a87cc57f28fd41a62cf85b89ca717cc22290969b531524337859b08f212fc210844b88024b8424688ab1142061c225490b884210044854d6183ba1e02466c5ab08f223349584bf18f7e47625f7c5450c6e35825f5d28d23712f8e6c98bbb8216352242fc0a110be4d52479c1e50c4223ca5dbcbb71ca606346ae4bb78312061c6d34b77a11247ba584c23925ca090a54dd1db09a5276e4ed896509a529ce0078bb693b7276c269849b01a9276e26989c109a6276c3e985af01aa2a6c5f58a7295371f5c3e98a9b17762b8254dd38d15da10cc05481d715362dc494d8b6f152f10047e747958ec21e524edc4d3233a03524ecc839080a41bc87c44d389a62c2405489d916ee07645f78d7717e2003c5f149d993b22fbc99780d493b3134c58489db13b2077406a8da9152d134e2698afd16ed134e6438bef294a134a0acc55d02b2210272ac5a11fb534ae16c831a97d702a4547800f15292f6e98c932497b305c48344bd787c24cda5e8c2d905ae50925e6d10520ad2bb606a8aed177b157c8bd4bbb8b5e02a458088bf001e2c1a576c5af015222fc5ec932f16da003c5ea43db82fa1c7c1ed4a8d8f7a16f2054c0a901a92a2e1ef95b681532eec5468a8b01521ef45768bf1179a2a54993938d0d022f845de8bdb0cde10047e6961510ba34ac72a8b06979b02a49978a8b15da2dd43de81d717a12bb654680a9265e2bb49638bd7179a075c5f54d2bac2a21740ca4bd78f7e2a5a5ddca8b177602a45eb8563160e4cbc5ba944717cb0c64b074bd78f9a02a25ddca8d15161ef45eb90e717752f5e0548a8d0f7a0dbc5e48bea97a32f245834bcdaa7e02a2576c7bf16ed2ab63298d2b11f92a6e5ba92e915c12a3655680a895174804054432b8a8a100425d84210655297e16594c289bb137454784cf1519275623484f2904305cc0ce451384660d0209bca5f28862b82054c1370a26528405481370f8a144c4ea89d726b9144e05487c5026e0354a8c851325b62dd2289c13701521f140ec95d9160d04de0548a9b01aa27644ed87bd179a1c6c09b8b77079a4cb496491ae826f04dc54b8bcd13b2276c0ec905d161104de28989d913b61ef409b81dd1611144e0ed8b7689a7076c54b4449916a1cc422440a995362fbc054951901a9071e019936681532a6c5f795d915362fbc06a8b732a762a1c0548bdf15362fbc8ce8bb902d61ef43b087b507561ecc5e88bc30346274c4e8924717ca1a5c34990ab0f2e23f496e952d25424e6a054cbed17a22f0c5b981a315362fbc3b087bd0a5e14f429a85390e4e1c945dc83af02d60354a9d93a1150e1ec48af8be723324ae45b9816b17be491c5f285970a8e274c4e886df21561e4c6578657095e12dc06180a9038e207c410908b11ae142c2838a8b02820ffc5eb8aed09ca2c1428984d3296d46665e181a313a627443cb879b215615ec3328bdf2986491c25b8be497a32a6c5f7919901a92a6e3b98bd10f862a6a0c0c02100520604a814a9b8f7a2a6c549953701a9439e1e383ea95371ef454d874f21ce2c144e989d10f7a190caf28aa495372a6c8738b0525962a4cb0b80d513a6274438d87bd2bca1ed43b587692c322f945e386070eaa4cb4a6256198e361ef424b81d70d3a2dcc312932d0ea9585e87392cb15261ef4ab58b052bcb03541e694c583ae2dca31dc71b0aca18ec3aa52cb81aa4b1e18c9446a1cf1f0c3de90e70e364f844e889d328ea181c55280d5258e2b64a2380d4a58f1bdc0a78a58a1cf1dcc5e84edd82ae4622552c71b2ad64b1c3da4a9b8f862a6c3b989d313a203545e8871b2bc92a6e3b987bd15360f7439395b7298a03543e189d317a22a9429890e707dd2a6e3e187730f7a27444e98bb9160a05a406a8bd110860f2c38d8bc32ad62a9496586870aca2f945eb932d07de2dcc18881a3075e2a6c5494ed19dbe380c15a8f0893373b4476f83811db925de4bb81d9133558560248416a28f0f248a34beb8f7e2c225edcbe90f7e2faa5decbd90f7e2f6a5ddcbbb0f7e2ef2b09c1d71511)))) (q (q (ReplayFast.packedGroup 6 0x17a42f685df0bae2934520837f034607644cb8a2f149e13dc2a1929e86ff126c0c08a5b0ebe27cc52a8191148211e433785d70bca19ec2f485ed0bbe293409183790b5600a44db90b3131e0f3488e8335132e14c42a794b32b36293c46e88c111964c941bf83831f4d27ce091849b030225f69978a2b136d14861e6920a893728c44f9849b0246064450b852112ba15343de85e50bae19ec0ec81a3131a25f44cc83af02d61d7c3379247253e25ec1e58d288a43064450b84c90a9a28c43de89f30936068c091895d290e07644cc898d078e1d7c337847927064a7c46d85211a5222c4ac14a1794621ef450b8a3f093528c650b849b0bca0b145188a3f801e28fa518ca170bca0644091849b13e628c416281a30a9a521c0ec89990ebe26343378d41253d28c624d895d0245285e24d8a2b024527ce091818106f217a40149339066a055c8a78a2d0f960fc411894dc933b07744da48a1879a5092366cf2f1e1e09f473e449b82461b34997818102461b349e785e90bae26c424d89bb0e1e1efc3748bbd13563234a4e449b8302048c36685a103220064013802129821f5c4ba92031356323431b849b1872251407c8099061a01b46a880c9133d1b364ca88a10d9a25d2450c191132a26d426487c50a9a06041fc8027004228bc4d894a527b2251407c88df114254444d58c8d09e218dc8dc81051c451b360c88995136a13243e2854d02461b348ce89bb0ebe16542d988dd11820c5c4ce81ff13e61df436f86e9142e0d1a4f9c66f135923463e2854d0b2a16cc46f88d707f22b9446892210dbe26ac4a089b08d9b06444ca89b509921f140918379003217a4014802700420cd44d0871506de27cc4dd86cd0dbe1ba41a18a1782c626c24f9c3790bca009c3e5953b1f8e3e841369414932b048c0138021079a50941f38319061a03ea4c7c123294a28524a0c55926e9231e2759038903b1d7c2d5847917b5200e79c8f7b04ea403239dc1632af90fbe4a0895887131564a59424d8dd22862091c3ef12b2048ca52898682bb0fe49ec8a2f1431048e1f78959030228940c885e50bd217b42ef85d7024626a412487bd149a1efc8178a29141e24549c6852f1432430450986870849048e0c08a25024627cc1b781690e2a0de401485e9066a20742aa83ef12b206442d585e5004e09346468a0f0842057413680e307c20e244018d271a0e0dec68a43898bca17a42f685df0bae1cea0aec19107de25640c08a250aaa207409189f30e2a0dbc1268a0f084232340b485ab0bca17a42f685df0bae05744f080e3061e0f84177820907121cee3de88c714990e261b781690e2a1554401944119ce0e14693415d944a27cc38a81910bca177c010829f04461a740ae424d830228940c885e5205e288416284c925fa1654a358a2882bb1a3c2d58c8d141e3d4c77c8d370842131415a889b0e75048e40e83ef12b2060451283790322179401385df131e10cc2628c8d02ba47f44f0826d0d3a1a3c7a99037048e093412580d5062a3e4c9778e2d024637740c68fd682bb26a40b3838913c226a40c185e50bd217b42ef85d702ba29343df91d114510e260d18388931f060451283ef12b21794507902f058a46142a8481d87de25640c08a2503220fe42f283fb0bbe18d431b8a0f205e025451082c508e24d3c26485591432284c9ec847911b622c440e89f3142e278434e81d9093e26a406183df2a4520769ec88df11ae4844514946b0aa309244d443ef830215446438987103a0ff42cf84fd0ec2163400c802107dd20765128019004228a43af87bf0b424f3c50c8a130cde0fbc8b291cc8aa30604510819107f2154434789e1132a179451282c5144213349ec88db103a2504909925f13e626a406394be8aa3179451282c514420644266810307f20fec4c78a1927b2236c46f88e1116222844848551141e27ec4c380970ace13bc23649fb83ba28824c7ca2107f2263a2a8c4cd0aa218dc2108bea932b28644c7ca2f12810fbe0eb906487930f7c0fa817d2a3906061e4818107de2504518818102060f24010898f03220fbc2658d7706f2179401385df149609b44bd89fb0192088c4ca4a4b8f9e0f2c9794a31830207741f749fb8f9e4df45914995804e008407d85e50bbe13c434e8dfd1be60adc713498f8e361f3c26343ef8e3635dc51087cf07de131e2b28bd287df35dc0c081030e3628840c883c907de0f343e7956b2656162c52589fb132a00640138021013228c4263806d131e03ec4f580c9075a352a525c027004205f41b681d514930bac07d494183ba261a346c5430d190fbe0819456862317942ef83ef06221a720c0ca4903021f3c6bb83c91282009c0108a4b128a0f34ab583ef284a2f4407d4a4b83b225aa0c0ca490f9e387ca4785e506f2009c525826d0bca175c341871b0f9e0f246bb85e9005248041f583c714b2528c0c08565272e13ac7a48ff907023eba525c7cf07960c441f64a4992b257645248a291426064450783c9130e36a428c8a1894930f244c38d771442153c0c885e50bd217b42ef85d70aca29342648a49145216542d988dd11824c7c97d4a498e36469c947946b26fa0f740c04a478796551250ac171148d0f261e48a1502ae0de401485e906920cd40ca8235067d2856a468a14948f009c010928c942b52946bb8959142a076c51043c9a94a) (q (ReplayFast.packedGroup 6 0x27ce08d8c4893e317fc84b496b87fa25aa2b9c17f0ae5123e2c091ac816302c424749c581622bda17ec2fd01a926ee32f940691e3151c47849b1897e549a4d0c0c92a49173e25f85ce8d131efc344499789b242b2434c4d910d126063e289809323032450d498fa9f2537a4c2c025154d25be2cb92e092d749bc091496780fa26122b9c0850ae51c7638e862b27c10886110836c92c7062c03a49618b4a438a4a8c60323c525062b185690fb5242e022943d26d62daa468c2a5013a502a463cea11d361cc474f485b8a6e0732292d38b14da13645a841b1a98609940d881d08a3f17f49ee4517830e393a260c4c12ac902362b3808d032d130e2618efd056237d2261c2ad055638ba20fc10b060a216c85d90cf20b2170ca15438985ca4f9a1c1c18906e10c465cb8b910dd22e520c8c69b277d06061f0932282bb07fc94241238706048ca6a815d03020e240c88311083e518c37489f2883f518c3e0841f03b226321c4c389030205742f285e90bda177c2eb8a4d147d0646a52812307120c440c0815d0322130c4b9896b12c21f042ca854d0a4a11e4acd88dd115219bc24944c38e56175c4e28019004e055c06094b9052a0fc43de81db147d0e0e091838312c628821c4c96302450e0e0ae872b062252c40c0824928b90dfe2cf85be862351cc09142c58a5e4302091c37f058a06040ae81230fa21f2c50383110e5617a4014838286ff048c4ff42c582460b144ff431183b225fa162c181145605740918311140218dc0c884c50e5632342f282c5118d0c461888141024606040ae872b03220fe42f285e90bae481450382c50a9a1324501959b11b622c4abf89dd2a76282c90d922312822812188c1230622281c2f2815d058a060439583f90bd2175c1bf81db03b2521c4a8897f017a28bca518a050e1e415481985051cd90dfe4ae8180862328ac0c0c12306fe27fc0c0812306220dfc9978a0686ff06041c4896314420c460c0851f0622529450a831186220574091819106fe0e244bf8a01216627c438a836f2a32130c50585950c6e4bf228ac71502d2232224ec515067a145a1c4c3bf26a20e24013802101f6126e18683e687130efc0d993d3227217942ef869d25590dfe1bf849b07121b7c1fc89410939149626584bd12c112761bf849d071205740ee87810dd2263a24ec38906fe057446889910dd251cc4cc438987120dfc1df815d03220064a399351093a26644c8898d097a488c0a0931d07ce4dcc08e95c0893b0dfca3990b3062205740c8849d13f2294438a836f0b2a120425e8a3a893b0dfc1df90610a6205749a890b3062206442c8854d093a142c845891b11ba419cacd89f4893b07742c880c30312242c9ec848111b6149438a88b113ee1272485c3f907f612e425e846d023625821bfc31102ba048c0c8897f06fe54645058595216627c438a836f090212f4501437f824605744688a050dd20dfa468c6df07f2250228fc181024627fc2d7815d0e5651ac8ac853d0fb6492a225c44b22210c4609187bd062227fc250d24b089714f48ac431182ba1f04091831106ff546450543118f7a4cf20c0c181024651cc4d24181830225d41bf8191062226d4264815d0246269439580190052009c01089bb03f6112c4d0418186fe0c442f2815d058a048c4d2872b07f217942f485d7145e51cc4d8867b030226ec38793b486ff064418889b5099217940ae82c5024626941fc837f145e26c42c893d911ba22a4a3989ad030211e4249437f824626940c88311136a13240ae897506fe1cac00c8029004e00848909473134226ec225c71506de23421bfc191062226d426485e502ba0b1409189a50e560064014802700421a1c3d59473135a26ec28f88d106de4bac19489a08623048c4b189a482bb0dfc0ae88bf0246258c4ff415d82ba28840ae8123140e210c1bf415d86fe0574250844b024627fc1e687cf062255aa28fc4bd0b26147c29285b32506427a225d1e7089512860ae837f12de12840ec899689430dfc0ae896f0246259c2eb85e506fe1c6c0c8896f1086128433d8a0925a21a1c50b941307f228bc50c890b129a283a50bc8431451282625088430322009c010810126fa28a433789e101961a3c71749f383b226424b7c12312de26924cbd4a5131925be42189a892cf0764a52897e82bb0dfc091896702ba25bc4218a44830326b433789ba82bb0dfc2d7812307f20fec277818102ba28042b2864708d506064b3818103ba210c4c349958aca11c24c7d47312e5259e091895110862562250c5e50bbe1c6c3e3928f289a1a720aec5e90bda175c2d785e50bbe048c526819112a2132c4ca897f0942236c4c7815c8943108426588b1132e12844b389fe932f031c3f989a4932b07744a8498f8246254450a896f83b626924b3c6870d1e27741e58a368aa71c6ca26444b8e364df4888437f86fe52940c8812314120dfc225855314a9232e2828e5c8aa7265c1bf8123141207644db8a2509370efcaa7444b932e290423c9473017a1c4c52d93cf13ae28cc6498a4f0cea108425d855308950dfe0918a0912c60dfc4cb896f03ba29521bfc96f06fe26dc24d81db14a9126e1bf89b7145628921bfc12314120606013802112ce2f6407d412386fe048c4ae849b030226544db4383a6720cd4516437f893606044f98a5514b61d7c0c883f90bca) (ReplayFast.packedGroup 6 0x1dcc19b8cdb0da607a466e81eb04520c7c6688cf10cfa43fc310864b00f1206e19082ad21f9067629b852b033917ce27d85330a5622442384133903632940008cc50be60cf465e802f044a08cc6688cdd19d2014430e813319c611144b187f721b208441a6833919b504ce0288001198a0cf465e802f09f64344219833912c604cc66d45f39036000466284fb19e6220c112823319a2337467485f30e6a2244674861d194a01440008cc519c6111431c88f521b208441a6833719b5220e66e881b194a32f40178001198a13ec0c582250466334467480510c3a17cc39a88f719c6434421988fa903700041188cc48003000466e47e98c3a50aa397c03f28750e8e2c2928686430ab49fc431f8c4a1cba0c7cbcd06a1061627d818480030004668818f07460c841178ca5031a0c7a397c4ff09fa1814959432199b207b43978cb702220c82397c107045e32921d1c18f19b2337c13e8ce90bee07dc4158859000233440f683a3194a28cc65b810b060a1aac36082af19e233d43d58ce08747063c0f9806b0485063e0008cd103da13fc27e818f19e218b41158ca500620e8c32985ef0be21814306835119d233cc417873509eb21cc0c6837687470004668822d000233441158ca50062337c5169135105e436c441887319da13fc2808ce909ea338c3978cf30e6a1dec9fd83a319b51cbe27d95be89eb0004668818f19e208ac652803119be28b489a8831112e33b422285fb19ca280c65b804f020a534a204c10500e50e0e329869c831f10241c1800119a208ac1168ca519d200c4a9888310d521a7c3ff8ce519da13d465b804f031d13d6092872e881313d434385830a6a1022397c299063513d6343841f8b0638a2204c3e50f750e0e0008cd10b0614d4a7b431f994a00c466c81f304860e0c676898b04fe20c418f87ff009a01ba1c1c00119a218ac01884fb287a1814671860306a220bc41888730ffe0ddc03b872b27650c7e0f99135105e20ac439885906e20c141a4829f1611061621984452536338a02ac04f020e01ca000c4fb10360c7c41887ff105e220c00084ff0a0214ac51b8ce3007201541a4834d19b607c419a837919be0e0c5198ca500a24fbc0c2840905aa0634089807519ca10cc1d0826f145a0c6c34083e522aa13ca204c31f10621ffc51b8ce3007201541a68cdb03e20e0c5198ca500a24fbc0888cd88707337c18f8a3719c600e465b83830812049c20f440987060c7c51b8ce3007232dc9ff8cf10002337c41788730812107e66c827d08170aac20f44098b0a14dc0e685790a561eac2de823719ea14d42958ce90eaa1cdc6568af287070c7c51b8ce3007232dc02988310ffe32940c7c10527dd015602a8cde830b040c08f8073087e339202ac31f146e338c01c882f10e620a486c820903e60e0c1b98371197a1cac0c1818d031e06140208ca500aa336413e90a904761dcc0f984ff081233cc1a0877b03e233b45198605149232da204c607243501560938055046e33a202ac831112e20a486c8ca309ea483c397804d00aa014c04c87e9196e10cc8458a33081237442054a4989fe13f402993ff042233c430c92b294831dec2694a379066223441887ff09f601145208ce5146e33a49e2955f194a10cc0188051031a01d2520c04509f63da467495bf082e187467984330e6a18e251bc4fb287a1ad4676431f89f60c7c27d881a800313ec000881b8c0617f4671943d19d900060008837105613ec18fc35103ee00e4671943d145a337a000cce1069e13ec18f881b10520004907821119d2170c1a880390062338c9e28ca4800313ec000805106a254c4652860319d24f1467145cb80a60afc105431f863e337a190ca3319490c7e670834f0a6a14dc104836d0b0a160c27f850107360cd466d837b063e0c8400485ca946700ec27e8501014248a2518ca2d199a09ec6624a2d850609dc6764a2b997e062c6544a1b8a56163250bd41b06a1285615d806e826704cc3fb4a0ba7e220f440580ce93df13ecac649ed8042009c07b49eb8a8a45fa4f3c9e709b2135456249e7957e138464249e58a721ec425744a98a6612a42c649e3815603da4f0c6e707c526f6631840118f5225639383e28727193c15b93f9112a094a1c8c393072125ee4bd8f930d663e5a4bdc6a10d4e3e424aec1b3230125265e3928e8f2b27944ae812307f2006401089bd0fa6167c8ab87c9138227b4a6885570f2a16fc4bd89e313ce139c31b8401129202644eec06d1b9526f64ae812313de26f44f685a1279e53444f38bf113c526f66bb895d92ba27824cfc4451ba525764ee89eb0246282c4cf895d09ca45d40ec897a92bb278c505899f13d6048c1fe83fb12ba26f49e381d9229e25ea4dec6870bbe175c2f285ed0bd229344f589e529fa238448488dd1182136c4f793c90cde1b2c8d482fb13da210c4de4a0b93ba048c450c0e5114127764f5894913c207740ed897b2ac6267a4dec9eb004e0e5c4ee931f137a07fc14e4a0993c20c044ac4a07888a102a1d4c3a920b10e8e1b983a30692531a502c9db0cde2a3a501c0a1023e129c0308a4894031db45df4849857a21224ffc3d916c927e630194e08eaf1f143ab49a1860226824a8c03912a113062cd84c08657165c19549f7807257da2fdc5fb2ab127d636094d6930b009c4c2468d8b261a32468c27511a1))) (q (ReplayFast.packedGroup 6 0x181c46c45fb806617ea86dc0451ed142b616c81252315427e3df92d69e5302dcafe4cab8e862c6a608cf29259d113e0c1844e8a2b155428a4bef8f7e2fba431c09d10c51dc63b88caa97470f8457b4b7f98222dfc0648ba2a12f06ccac3491188f22442849d11b0f7541fe1fd83fd17352bde57b9176a0cb091c5f649118976244282cc747210940ce8708fe19cee4b427ebc42716d51c3627d870d1b9d3e9e9de8b649f4b12c4091489b83da07bc17747e3995e19f206cc12301b1108e2c281d482db1f8c476816d0846226a7d0d1df0d9d3d4e0d983d520fd3ca60f681eb04713c9e37d90e09dfb108425d91ca9df3492c743872521413a86307846e824304849a84e9f8a7a1d02679c72707be516a0e9c3e1032206bc0918cf283230f840c880f50a7a074a3dcc72707be1d063dc87410f753a6e860867722d93a4e70191131e113a1e1ec90789d03492c1ec853d234538b62ee8e2c9cef1a6c09190de9ce7446c8f94e55978e03f2720ceed0d663bba24fc0c9093d38b62f1869c932f1c6c38186f721be1eec17b82192235243634d92d08e831d843ed4723932e24343a0441588421052332c47f0cc90da639183688233159c04981189c5319cc26945e18bc2179c34e4e278e36388e3a694529c3f553427740b583fe125405a4d619f8209fc74c441586021052648c6f50f31319e30586150ea52e6e25b8122969f1c6c3dd4a3b8f8631ea51cce1f192228e45cd81d903b62d3c0ab92910f0128e66338e1f19220f349068b4f147202e46b04a399476387c6488a39079a48345a793851ac1387e6338e1f265e2e6a70fce1f169e2f243e88c669c3f319c0eb8fe10f0137f61ec876d034e1684830844b284a14dca5d44a981620e42056c0630a66163425480ac9beb005c00f85690aca02626acc4cf124535462bf839c8d9b1b346ac82771aa135666ac8ea69be702e404985672412441ca9c4ddd84ee3c326e8cd9304ee35ea6e5cdeb1d120a9473b4da99c9a09c472142b19e6a0ac46fd4d598d9a09cc7474d519e5e09c47b846e1ab2e35443708f7a9aa34be41398e94902f0fec1fe84af0245188e31188171aa209cc1408e809aa33a4c13d8e72902f188c40b82832a2d352e19791009a83029469dd0512b621e6a4f5c59713d534deace82670f3534a601c860327fd349e6938e991e3e09c47b24d279a4e3c1c13e8e749a4f09dc1398e869a2b168c3b186f90f31341e1558ed699eb0294a104cf381d24262678c4d1268933b62cf8a1b22b533a66748187031235f2674cd59031a3902673c54d0b650db638f91ab06d925be23c896e99cb17448f84ce38d321c949684ce18e365742162c2c522a9337e0cc816f29b9337627086ce99b70cfca6e81bd003a4bfa66cc0eb210d33462c387af096d331619886dc9613004418c8201161132fe3b087c70f353236a1b8c8d03ba075c5c94c0b981632fc1d683b3170932fe92a8b80997b3c9c79487311e4532de2d39076995b069c7319265054532968558ca3a38a449a64fc535212644b2649d28b0e9d3236a1b8ab903b229ea4aec3d912b9312605580fa9873129c2764c2380de0aec9fc4c218ba2505a5dfc11d26a9114e5df8c0488371824229853f0c92156c20d4beb808a25823aec75d18091b2648486c897b71dec8544bd980be43ca5e6c18d16192efe3e28c06977b301c3df8c0896d715942364b5b82464d4c34e443796b610dc2a1854916bd292e3e18a4a96cb0a7431180a8969336c46bf83851b452bde3b4876b21be4d7a572c3ad16f92b0e30e910a954f36f46df87751b71293e7f58a4f1f4929660f681ef05e1293e1c28f3894971354561932494931c3433d4835906a1df2520c54d0a86327a51bc615223528b64478ef292c70ad415e8ef0921f18449b148fb8cde2dba47bc2e1298523d61a3878d049d236627f84fb280504ce156813291a734d469f87351a1d06161568184919f1dec69d489790e620ea154c2a927ed220e27f84fd25891f9e1ae85f28ddf10cc4f845f38c5a0ba41114185869a04ce310820c80f30a9c9f94001800233140ff8001198a0e8c19e8cf3066e336c3698cdd19be04cc66c81eb09f601e43f3943d19c617fc441839f030a28cc11a8227196e33a466887e90e6a20dc46c86ee830b225c0008cc50746337419e8cf3194a233c67485f30e6a06140ab818d1691233e0008cc507460cf467984fb0fce50f467185ff07e60cdc66d86d303d204cc66c81eb04520c7c6688cf10c420c8441b88cf0c962eb244bccdf00f2220c1cf8001198a0e8c19e8cf309f61f9ca1e8ce30bfe0fcc19b8cdb0da607a40f584ff09fa14d4295872b0ea64a2c3778229063e192c4878cd119e2188446948838fce000466280d5015233d4441877310e9220e3e584d28fcf000466283a3067a33cc66f813319b2160c2bc8ced0f3a0a04520407980f2000466283a3067a33cc19b8cdb0da633742c18585073a04cc66c81eb0a6a14dc2bc8883046a08a484a8ca519a20d3487f8c230fce1e7441d831f064233c2441c001198a0e8c66e833d19e614d4295888280f3000466283a319ba0cf467985350a5601e4441cce90ea61cd40008cc5074633742c18585066e0e7466d85350a6e055c599818d194a089c668836b069a308203cc001198a0e8c19e8cf309f6337c3bd8ced287a338c2ff83f30c22) (q (ReplayFast.packedGroup 6 0x2aa626d8abe940b183c93449b3888e10fc803960b1fe9170633f86590dc115861168ef2877b08dc23090070d6a3ffa0e5c34f241d03c60e585a101e21c4c48a85bf0a62047c8518eff0ac103c60e580f10b820ef457192050ac117064d983f1039648148ad89b31ef603c40e58ae31792348c2e08a0514f60c045bc4a05a55e291c554844f06022aca2e0c5a10b8126ce07881cb15c616845028bb101e2072c5028ae30ac32f242d0938d0b7a4a6c2b089b2940b2b8c5e48d23240a0c4c9c6929b248a3fd43408a0520192ec649980fd1382386a2dcc76d0f6e4924251852f0b7117062e0871b246d2b8e2d08d23212d072e07884a103951fbe84589ea839703c43f780bd0395294e25392a2945b31a463b840118bd072e0788a2d191a544427981cb1ffd28b66f787ef9a4649143f7487d84de0302242c725044503c624280f1034e16840de8041122a14c40e680a12256047c060855f187240448308d2322b62b5407a8bc9249a36fc99695910ed6533c79c8a2d10fa3dea516c111145a2a6243ec26f052a0a64757900d0a3e1a7c414900721b2435c1168d2081e3121452980f110fa2b8c7ff4b99817245ba575d3cb191213446474ae38e7a31a243ec0f115c612140918a53143a3f2a078c48501e24224ab080e50a7605dc575887d09612bae2bd83fd0b0e02f48eb87ef2b461e6a43ec48501e203940d381d12ac214f429d8d2319a21ecc251858d0b4e2e620e5caeb09a2279a0c0c4d1159903c6529887d01e21c6c2798d2329c6474c0d3818114a630140e59425267655aa0e5c1cb186103c652980f110fb303463440f194a621f40788c6890fb5094830933b1d3d03c652981a703022ec4602959109e612e46918c3101d630dc078887c986f1d842d38ad490fb28745108c2d18fa31fc59f871506de15547da859b2686427c36f887d18ed30c62798427034e386c0e68cd106c23bcc15582b51ef60e3c79c4bb194a631a45d88c0d9ffe2ed626c8ab8976305c45da920d07be4e1c0d392890302294c69184f32676159c8e9872504463014944946903de533c2f2814d10812e6605e87ee95c713bc7ff8ad11909294ea8c83cd266a1fba51ecae314b927064e09405018a032c55a49c194f62e3c0648b7893673fd452991128fa70f2c1f646ff801e2b32242c4851366270437f87d31479294e52381d714a6446455d4a53801e09245594a3d890a26cc4e086ff14a628f2554cbff001e301a529cbb1209e09246354a479672003c5a04a3d8b3e4e349018e0121d51bfe51e85a7191a1d849478cbf0f32194c37f906c947b323450fcb93049215b24e0c485143e2702516c2a1054a0a9c51648858cb2221412a826c943f19842cf92150c1a2aa416249c1890a26cc50f95d925724e841d5919d2a7628f45a88c95138230c251ec5a7001e29545298a46943f46745788b83138257645d349c186de3f1a4d9c485138212148d88a3d090a1d8469185a70f361e6430689b32b4619fc47e85e5195e43040d481ab1726287c83191870c3d26ce4d98a1f017a418a4d9c7610b4e1e6c33b87990c1a1b7c4da89b3173a2e9c74d916d0f6a2e644d989b50ec21e640a183e29733466c9768ba5005a2e62523cd37181a3ce251ec485148e28f43809484947b54ec3b094c10b4e1e6c51e959d1e7230340078c4d17bd30366299065182d28f63b085a70f36521c95c860d27420eac8ce953b298202dc33b8a53147a45b405e8c0d1a462b345758c85018a159c8e98bd91c35294e3b085a70f3619dc306800f18a6294c61b8c1703463a6c0b5924719321a5c8554a47890a54ec3b094c10b4e1e6c5238b7d170e2dccace9300948f530452380bd150112168aa8485179237bc3f75155890a45545e48b92a2ab12145e487ef017a31a40079063158e40347da8c7e9a4321fc7794ac78ad2389a242d155090a2b1c3f780bd0fde2a04523ca4716fa0c041898f7a890b45545638485291e1fbe3408c972019121653c9177001e2bcc3f78d210b3619bc992900d1256121495a5177959a075c5a84ac79dfe2b1c8068def0d01388e38d94e31c45121638d94530e9a183ca718ff5090a3ffa642cacd09de323c2668ffe95d72b342798c8509be3ffa574caeb15de10045745155a09e455463f8fb5186a4032827cc8d271a413c902929b21d5413e8b28bb1a71a1684902929b17623fd4007904ea2cb2ce40eb8ab2a2b72b042768ffea2ab4c9c9c6929b22323fd41249112a2334c9c9c68915253615847fa8c6118d6100463c50eba2263fd2811cb8d0cde2e5a77fc3f10b424462563d38d240a4a6c7fa8def140b28144ed8ac721fe19cc0eb8b9e940b19bc3388b01140a075c5b74e29910a43aa64bceff1c52325a7dac66f18d13bfe338866f17bd0d567ad8fb520460d5477f5139988a09245c25127990209245cb512184922b9a889d40f171944466208c450dd2311a880c26f20ee1e74ad88622937f00ec4df47298baa5802110c729044143fe338867316a543f6338867318d943de1598f08a1e70f947b24a2da02228b470d50e1806201d4a0c83a4989b30341238c4c916f1cd47b94449916e11247db48f3a61a192241fc8f3107d105626686370829437e3018350998b205c9b74a078e064eea2fac5f5140d0496092933a91ef23dc98942c58f920b121d2c03107491dbe3b78cc491b3) (ReplayFast.packedGroup 6 0x26c14c80790076049c06080a70356445c2d3960c813701e47bd809b046a401c14681290d863ffa146c07901360a6c308803b11a1026e03c828d017a026c7ff8f7b057643c424442bb9ffe10247bd428d80f2026c7ff8f7b00760a3494980c10dc2028470d810f09aa2a3a146c07901363ffc7578f7b091209bc28f8433277215847fa409b9d5e3dec01d86670b5e12e409483bd2526030479c86e1013602841468e1b20220a9447e84f30d024ec421982ba877b16bc09484b90cce09bc1498f39051a404499d84f31c3610cc23082a5013a0aee7fa930713ee2544414859127b2435c46e825311521944249428d93aa1aac80340799a4601e414c828d008608cc308900711fa404415d86a91ffd0aee14c812b07790a3603c8dbf1d5e00c41468fff0576401c22385f70852040c08e8e1b009e507c039442985760a347ff80790532348ca7594e50a3e11bc022860f1216258491c84290caa471434142bb851a3ffc6df8eaf006201e414c8d230c0a445c47e81fd2b46173479485a72022205c32b8caf1e7206a40dc8e610226061c15d811d23ae386c259804d09320af404e8c83019e10cc40387fb00e10aee2d7851f01821494022856708b611b2146ceaf00f20a642d7812b09e613bc88b85a7051a23f430690cc851b36fc0188433084e348c14691170b4e0aec80382990b8218349d890130f323fd42c3954d014203040208e6110b3180447f8e528b83445c2d384270532348c794867f018232bca6d8011008201140d380f7269e02341868c8c85770a64691860511fa07f48088caf037208b47308ef328d2061c02893f9057601d203cc079126e21647ff8611053617047bd4859a94a184414d8f7b1b7e047c4af8859200d257e308829b04520a4447e8fc707e251a41798bcc926f1844021829b11a3348c1decf29018101e67bd8079017a0ef47ff848900f202f41de8f7b0c0a3ffc2e0c8fd08110ef60818dbf1ef6047c70d83bd200e1704307885991fa2afa2e0ceaf1b7e013c7bd80311fea53bc02a94d30fee1b8486c87e90d563bcc20e9010877b3abc7bd860521b619fc47e8ff50cb240443018f390dc250349ef40799b7e3dec03c8fff077a12263619006877b3dec757860510b20ef421986051ffe045431f848911fa4f2405f85611fea0fe48718d1520d613544af456189aa2542244cfff08131ac480840799b7e3dec75780310b5e01e480385f709e610cc1a8803110621ffc02a86ab1c364cec80840799d5e3dec3028079077b09bc2e04079a1b63fd430185af09e610cc25c80310cce4f744fb8951105220c42c893d921b2435c3ff88dd00aa22a470d8493267611f4808807906423ce477982dd285904b607884090ac208c4757900d0b5e04b4468812d1ffe00ec09395c11e7209e42198489077a3fd2468cfff024e147a096c03b024e570479c827911a2401c09684611fea2ec460648d188d204b22b0d00d1ef6102446881290ac123468068f7b081203c446889370ac112262448950926f11a44fc48d1986221667ff851f89c22aa2204c0f10812147c11981eb1b7e40342d7885911a204ac23783f911221564ad091e091a340341199007052a010cae080c11e7202843268e1b11a2089477982b5297a3fd430b804312c203040d588ef037923461128ac31de5216642c8103025604747ff8e1b009e234242cc295008603040508e1b009e13cc7ff810911a1147e20480f11b7e147c401804304de4a4c80694a510b1234602589b31fea00cc9eb85fa90b33f1c1f8818d0ce62ce228fcf7b201a27e47bd900d0ac23dec0218dbf0b5e436c7fa8033126e13cc219851f1c3601543fb90d711a2216228fc5af1b7e13cc21990db1fea00cc99d90110a3e0144190883d0ffe01d40ee8072926f02f41f880d490b324dc79c451f84523bca204cdbf201a03c475784091ef6147c42c49f98d6e401a28fc561006209fc28f88310ffe10cc02a8e1b0b5e047c99d86a5202121666df80f1081203c47578f7b201a09fc28f89f91052435c2d788591e72234470d811f09e521667bd827f0a3e20ac42c8c4d020602f418286a5053e4eb48084c4d986203c24fccf7b201a158635e8ffe88134034757840904f23ce4052826f276e40446df85af0ac231347ff89f90d3e401a4fcc12b2b8201147fa8433014a4edc808845709de27e44e2941d063612dc642d33d24f527e616582c71c363bcc9f889f9106d313621982791e72029413793b7202200c425c8c4d1c36013c08480730fee43649f8869f1de608b48034c4d814a4edc08e91150596198c954885e8ac316bc2b08fff025613ca5e5c82b1315158605293b720221a8c80644099d5e36fc01885af17963ffc095851f0ac220c486d87ff200e3134219869f2022049470d804f081131367ff8c318b5e13ca2b0cff51ffe04ac2d78dbf09e610cc2b09007189a534c0278c30989b3ffc2d781051863386c0928c0d8d3e40422b0c1e310621ffc0188c0d29a601442b04c0d8ac201440ee807497973abc5e58ff5097236fc018851f10621ffc2708c0d0c121ad48034c0d808a36fc93490e308661564039804d009e014470d8ef3045a0b444898bbe97973abc2fe8dbf00622f2c2fd4bb1824a08ac70d8ef315c7172441481e2851b0a3459a9245272656744d1856e957f1aac8084aa989aa2aa2096c12d09e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11a422b823f0c8e13ccb05909b077a2d94808904f087e279a441c0412ae9171678f8fc104f23a62234c2b100f2115c8658883025613cc56e830d17760c4c05485c508520ef472985b914d60ad42348f330d663cc22e2c12b062613bc2798adf12c60284060808f0b892b7e1898427051a5704a0e8c8529b51716095831309e6258c050823f018219142e280412971220e86582b100f2115c84d90a1077a0c4c18c82370152220c56ecadb0f8a1efc56e4adb95be2b6a5ddcbbb182e1f0c60d4bbb8f8a1efc60c4a9d953e1f1454e4a6ba0220414729488396ca044c80842b180f2115c158812b09e61d2432387b7a9c647ea3a4d0cb0fa50ac603c82b121411ae67758f2f056e3fea158c45700f208dc35c86472c160ac405e80a911060ef45b29011209e16c421f8c5e856301e486582b109eb28743e18a2685631ae422b87b70c7a190c4418079046e0c6c13780b7017e0a2c27a86930e36293427f85e90ed20ac455244f58c8e582c3958ac11d4e36d47de8a6b27ba13d441742b1856243ac36e42b18e921b5c5dd82b107c6069c73195f5095a0732441d09b00f11ae63db807908ae114c84d83bd1106047405e80a90b722d9472986b9056a3cca441c0792136189422b83bd2196551c3db823706362b0c13780b7017e42b43498e9f0c8a220c1a081f122364af48b687b521d713fc0f88347247e0cc40dd81b9223a0f8a441c645110617ac87548838c4a191488c869311064af48b686d70f6a2eec15883e3034e398cac4928503764476a5d8c98a2331da488d90eba436462274fcac32136189483790cd1ff23ef47fe87331d3d433626f89e6a15b426c312869d0996174c7538eeb1ff236d47de86490bfa01449ee8031086620c40c696048f6f01e422b87b7215a04ac27984ef060e02a48668e710d4e1acc34d9008a19b0c1ca7594e5084e18fc3228af70d36446c16a89a30f66536c9c780c0a15b115c03c87b7061e0c1ca7294eb01522d948508457061e432c856863d0c8e190c560869b1ce542b603c8ac321361a6c26550a1a1423fe43598ff6a1431ae435f9000a137426c7fd86a11ff1132e26c84caa1371ab435c90088f6f0ef414580a505921edc83c95b0989301846245097a4825362319c1eb0c6541c60e98c8ca0db3ab413c8f34a0cb01845df504f9a423fc2632d04f1fde111c6d944cb98d2132c632504f887a10fc6db4e719ce24002808cd671b7209e46bf4ff5a87e0284ae580c100824d025b2cb651ff13ed6082810d02793a8e7958ea304f23f9a51bc52f2a5118ce38d91f30e9e49043198a369f4f1ecc9b882668b7316e47774e719d5209e47984e618af61624b0880c09ca7385c6fdcdeb04f237ea07bc9c514be02ac07b805f00c612bc89b80fc810716c404140f7989203dc257853b226d258e4b18ef11dae0af46f849639ca6258c15b8e189ca73cd41618dfa9a433a9413c8f2c96cb3cbc13c8ea68b7339c413c8ed688cf06b4254878488af0fc422b80790b72432c2338f748ac331b43e18c6888cf15847d384668ac31acc7b944678c8e13cc35c8f7088af16e403c856107e23dd473086b30d72432c7b98f712a8e18945b2860b046a08a43248d9308ae119c6908af705da380c7298fa7817a43f40544e53820a2b0a690cedf2a8e33ec7308453192a3c2476882b300863e9c8c580a11eda1ec4afa4b659eea1acc7b986252196551c35c8f711cc22d945298e031ca61a6c1718d2115ed394e5b290cb1ca6114c9d68e81017a2b0c06290229f4f325408f8ed09de7044c6c94eed8212380a74fc775190139860f581ef16c9394e5b2865f1f4d16e686585b89c3709d478f4d07812e32325decabb0f7e2af22dcc0790ac216e46bb83f1177a02f40548e1b0d361aec3628d071ff2191c2754e1b85fe1d726dfc3e1191934de79782a11dd52ef635d86c51a0e4b647fc45b98ac201e468386250b72182c324920516b70fc43e9d27d18fa1efc63f45b98c4a2d940f7865f0fa62ef42dc82e30d362d6c3228d37014a245405e852f289a09aa69bc4ed225516e62d08b650cbe18948508fa7035a16e43d8912b0b7a14ac91b45b98eda16e493892488fa71f4c5b2865f2b023e9a5dec0a50cbe07bcaa386bb0d8a3fe45de80bd275a09ac34d8a011a4319142754bbd958613bc180869b1779327e0f5874f193e1d52683c6bb0d8240024ddc3911375327e30a8c9e9933398c8514c95851e4eb2644ce6303a931366268dfb054237c2626c2a51a0d04566a482a51afd043e08a8db5021e3522618c23b0c5a53325e6c44500a926fe4df824297771c141b54aa1953e2a843e08a9c976314b4297863325852006055880097371e5c19e90ee90ff435c43f4ac3957a2aec3e08ab8957f04445dd42b1835a4272153c2b1054e0a9470c4aa984fe40024fcc43309d927de08b8ff893670ab49f6495f8c3618847764951890a1eca49bc3fb1735234634f8f72913310cc20c480185ba41c2341c6a31eed045608a81071c25194608180f68b9b04c40a345c183de426cad8456180f215847ba86a11eed158635d86af201112260c68f6487d30f141f4445b9132200408980728853047416c84a7215a0c6c9aa817b2239102608993ee877b0b3432f828c857700e49ff428d85164b52096c56913e61c6ca2c40f185d22d6a04dd15f112101e6078812d1a46) (ReplayFast.packedGroup 6 0x35fc1388d668beb00cc2fa47499c2a0a9479847218e421d223a6d5731ce51c863a6907f010607b4092928f0ec243045d586e70c5e0fc439089df88a6088c153801b1ba91c8609280830e9a43040f6907f0e422eac3b086e722a2107c10b83d713be19fc32b812c93bf184430693aa8e9b04943a68c3481e318b40f6869b01e124de2eb8c4c8e9b02f42568124822b372c31685f31862013402d84050866534c08a46f5a25a1bd436e412d9906475a041cc19024a020c329812d0fa61d343f1c2992ae619f23a6c12d183204943e9874d1c461b14092812d0106194ca36474d825a1d2661a81248e3b1c7455c471983fe19f2096c125010604b414c84ad8ec2169c8b58798854315ec3c984b10a5a46ba096cc19024a020c329812d0c4a1a5c34c942d0542279c1778bad04790bbe08d950c854326bc229412d8e321b1409280830ca60bbc34e942d0e9a30643b08bad0e321f8c256812d08a630dc3a489f30b4e069ca5d8cd519f60a840004749824a50b43a48c84825b191c11c803b249a04b467d89371a251f8e092860505de50b43a680830ca630645d687190e4a279c229871b0c8e2b8c3f1947513be1bd2571cc19024a50b44f3845315d62a62177c1250106194c5d682ef04752b06149809a85df020c34d874d024a194c60c8761175a1c6430290f104de0a4c17782ed01421ed429e939920c203e2177c2ef07c22b043238c371a0e043a560d60b15823bac7f68ea71c262b8c797474d8e321b140418be302491c6609280830ca62eb438c86250d2e4e9411e4719824a30640418653193e13bc99d84f30d3650b44f384530f2a1c6ca7186470e9a277c38c4c9f824a020c3298bad02522f8c11e4c859a6e3dc2641c5a703521632626c5e9149930de55c87c51575306e59f836f1859306609283f1222e0fc4092808306262e9e5d388fc982f462486e4be3817a43c25ddcf2d1c86141479b49bb8f5e26ea5d3c60d25712bae11e92d9021d1f8e01d8099003e1f8a4f2cff71b6a11147f646c593ca1b1435f8f728dbb471436e906a93cb3dc43608ff68fe3320c575472587f60ff47d24083824a020c392957b20a11c9609280830cb207bc1da89e501560b846ea87f10eda4dc48f987210e4a1f4c563c67914992796092808313ca1f4c38d937120a1279683f81ef1756414432c867f0c1a448a4b1c01b25c520e62d394708fc71bd4651409b814a45f2041c09b024a020c308841f251e47cc2be858b05361f8a04dc96307e2279404d89630236305a04dc09b12c6090204dc96307e2020c4b189e5182e1f4c3b088391b5e047c86085390a5e1d8404d846c93cb258c1f8812501060a6c021896324c6305a4eac29b24c5258e4ea811d13aa258c18c830f174d12be25789e5085a4b0a4eac12501060a5c0219263024a020c0218231052e18440f5907f12c627541868bbb083e430429e853900d23ca484882a293ab1f4c20f87610563169c91c408381060ac41f88c17023608e2487cc5f097631c2158c08307e20ac4092928f0106305c38d8e27158e514c2b29329121d0ac604183f1010608ec3e990c10e4a4544092840513aa025c6df82b1174d275609287d3218214e429e852f22a2020c60b841f13aa13bc25285a7186e1eb40dc929d191927568608725080a14e4297876108da457ca1e4749822e3bca35cc70f27550ac60418be3047208ec4ea89370d71020e0418319061e30645d340838562049414c8c1b0562049414c831b222e0be462680830e91306e7fa91168107258c04147499dd63a9c7fd8e131a523fb2158c30d05620b541dad56b22a21f4a17cce1f193e15ec1da42b185f241fc18681250e9213d41588c1a876b161c1da42f985f20c341f087d3218214bc29e8c84993f19fc32b8e1e990b45046464c4da87a0114a7d80c098371c6c11f95730eaa37d45d84c19823a258a041c08307d5305e4f382f3174d2f8e76f8f09056e3dda5d5c6791d35270e37a89c2974f114c947875c8e3b1f0c55e42a7854e3a4a263c62b0c5e1c7426389be95bb3dbc2228f72822b04546c9410f821e2b746c94b9ba37e1c741114adfa1da0fb255fcabf17c52b767768f70957f2afc0828e0295b710cc2794aa582263fe2515c8050fed245e02c891693cf313476849378b62045c55c47b78e3647cc16b87b48e934a3c16b91a68c671c6c7d346159456343222bd0010d42400a158c64305620c262f483fd1cee24da158c63d0c862a9416b8e72824b115c0928225024a115c1198079056204ac85042b188ae049411882b1052a010c11981eb24ce53aca1f80c1212202840538b9b0612387c30a94e329e2327c30b89608c2b01e47208bbb1c3a1acc79982b51c2d0c2685080788563115c0928225024a115c03c8295046607ac187830d29d61d243a786150dee39dc319412580f2115c15889e70f6e04ac279830915ba04941de862d21960c4c11680a9287e39c42e28e5304461cdcafc90b315b62eec0628bab174d2b7618484570f6e04ac27784f313ce0ac403c8313045a2b7c0548e7114d71a9c35990088613115c3db812b09de13cc21389e705620c2416982d11c3e268c73049e7856201e422b87490f6e04aca71822d23f51ede03c82b108ae08b4850446985a60b3cab542b18562115c189846900f2115c4f38127046e1edc85049e78562115c18c80790152)) (q (ReplayFast.packedGroup 6 0x29f2572cae517060ec45fb4ae5875e2b9266dcfa907023cfa656c7791bbd2d7e3df8c528a9345b4924450b8a92142a578cb5f23762bc25d4d58b17512a160ec8a8495eb076c57a4a7783b229da565c0270036004c011874315950c2609180e706112d6e2e985db16b5328e31b92a511bd327e89d837097df1c545f74c91a2f61eea184c5d70611322e31a9260990b056cae44c838e060d1a03cc4e100f1319680f837d1e9d316e0f881eb068131363e287c318ad312634f8f8a9863174ca3b424b84960e4a60cc1f10bb207ac2f5870f068117762ee8ce527552d3626a84c916992f8e2728fd6974f0f641ae43698f8e4a3c8d9874e865b0cb41b44b9b9bae3f1a5c4c21905be424a5bbcfd3069e407a5add11b2702197c329829c86bb112c1ae94aa956f165c55b4449897611224ddc2e3137510d601f84348e4b1c9482f4b538e4a4b4a37ac4bb0de92cbe08190cc93ab047c4ea49038a02320a0bfc17f12052c2616e8c4895d70b448324ae38252046c3928b76932f226c4cb4ac7a63a336a3efc7df19bd2a868ba8df2953b1dbc945875281d303d409180e8948f0c0466e49e58c8e425a02dc05b1ef5277e3de805a93870c3c9b049bf9e4206346c049af965e1ba4599495181122c224a4c8730ff924de84495a4905b20b45a1490fa94a2a4a476c70325991c5e33895c482db23b438b816c920339447c285051f3123262a193fc914f1c6c7f086f720651e4e0d1879290a707645cb484b8ce2214a416c1dd1579207655e8c7f03ba2d0a2bacc7f172e076c55e4287848e19d4143884b109e21dc45795330aea430a3f3c6e90f011f8e38a836f25e91e4e1d895328e9b166c40e47498f7e003a224c4010a8a108422446f58802165c37a4721a532249c3a7471f88022cda38cc479084212ec46488a709191bd621089008dbb245429890a3023e44aa1b3c6e90b3248841b393568d8b56145cb421d8b320872317c1630f01131e2638b6285ab0b5418d45f3818248e405085372145149e0c68cb0898f2bd40078b52898344845a044ad801e28e2242ce6320c1114e8b18e068883174c9b4441b82560c6a1f4d13d15750f268b28b8c878b061c725436189be18dc036852722a50d76a24935085fb0bfc4d842f98e8e08fa158c1a72b1d0a86a8791cf098108762cd8a388387291c573412d8b42418429885ba824b16640e140f18b42357c2dd4083896a12cc296857b0b7501e626a8ab280cf01e402dc08300ce03c402d812505a20a6422040f180b6019c04182d100c20c6407895cb078a0faa078c0670626020c02d812505a20184610822280cf020c02d806701e204b41f880610fa61d844f981f5111e0872096c0f100ce020c02d8061025a572c15087d30ec207d415842a18106019c02d8061054204b4ae583e9105904b607883f1025a1f4a158c88f12a104b6041876100b6019c09282a100c207b4121882d0c561b9c329869d063e12ac49b812c8543010c02d80a1010608a4078806700c207b415095cb26aa0fc43e982a7a8d632b2150c05b023e1b1210ec4852181045663289e481e3019c041805b00c203c411782271736045467089be822b03c408d805a81e30494ab9806700b6020c0f680f1105a090c10e871f28a6469c947835d0ca643c462686f481e303c438d8125021f55cca2940f1810608a44d740678106016c17382eb076a0b9c1f6405b8106019c115805b021e2d6a02dc08300ce08ac08780f1010607b4092805b20fe0fc43b08bab21821b9c31789de80b7019c0418227045e043c02d80f1095a07b409286530c5a30c434e8727233a1d841b087b503f60f2461b84530fce50b417c811501520bf46938e031e121cdc06282471711045601d8653126e19e456386dd09fe1e4c82d802b2122320c09f8c8b1919043e041806700b603c41178b9b044e12b426389bf2bf2088a033c115021e019c1508124822b020c08781252ae6045483f806703da1d342ed90be822b043c0338125022a0a8699887d2822b0494329810f00ce1f8a087c06701e212b4092942d022a0a9c0878abf1541045609280670ca60ac4a368242821f019c1f88aea80cf03c42568083024a019c14c831b021e4674860862f287e088a087c299174e0c6a033c2a1095a043c0338abf186d043e0788125285a0a84256808303da41fc1538ae31539019e0788125285a0a842568083233a4e843b083610be6019ca1f829b0485019e2f980670022194c31687b103da18142028229063e4c3420d867f021e09bc54e811528dd0be63a48f7285430a84392808303da049494787610b4e194c3168c9085430a84256808303da0494a7884ef07f2183ca1e8d1512910a8607884ad010607b4092862b0c0a191c48784f30ca61a741508725138503c607882f901060b4c16783b485f30c34078c72101e22d6a158c6110e3103c604182f9095a07b40928761007603c483f841f17560ac2078c7610ca644a407842f98e4212b404181ed024a54ec61b810f09de1a6c83f82f88e43020c092821903da1c8483f874c8e4355cc3904aeb895a049438e8e23021d2b8e08782f997560be2487d07f01060494302862b03da39ca390c65301e112b60418721025612b4187812506321c9418a81ed222e107c1da8761017202cc9228c9913c112b63908315024a12b488b44cf921e133c25e8c5a93cf) (q (ReplayFast.packedGroup 6 0x4e8a261c3c302460ff41fd93a30bca175c189867f0152009c26182690f9e1012261c3c30bda0c22243c3c30246139c91243c389860f0c2438986898735dc26144d3887a3712261c48712b2121c4fd44ad85063a52243c8bf07864804240d481128a26744ba44059706200c78b827b1f350f0ea308019004e03041e185a102ae10121e1c3c30902009c00c80c1062605e2240c019005217b4074928887871fcc4b58c87129a13ca1aec79514120c4c17f80a882f325645228a20826f17942f485ed0bbe175c5264119988230ec2008c3c81ab071443140a9906a05e405484c3078604dc0d390d5095a164406a90b306ba077454a8a892a321c541b784d30dd2120426d84c9273e12e408c435d8986035409b81a721aa12b40bc80a9160e54641e684d306ba1ba457d875f063a2c021e1c0d5017220d426181790b5e0f0c2d392b92a32068490a870911f610dc256951910ce4ae436f87cb0b4e05e4054890f11fa19fca1d868d083e43042f28caf2706137429785390e22424446f807f11ae49ca1e1c835098605e405484d30b2a121c92b87b511f6153490c86df0785121e2698835090e20d460c4487895a02e426181790152121c26e890f0d1a1ba44eb938511f5243e4e593850f6913760bc8aff138e07649c28b6c890f130c25680b909ba4e143da88fb0dd2121a47dd30902f11ed60bc8b0103b22dba26ec17907fa048c4bc910f295d121e26e817903b202a424395bd15f5137605c938502f202a457084dd16ce07e45b4875f063913760bc871506de4e7a261c15701aa49dca52815702f216bc57e9541229e4ce401d87b509ba03049318023014e5374118822707e20f9c3d583cb1c3e1a0454388fb09863e2247dc4d302f2243c0ed88fa921f36b45474835906a210c06a483581aa480441a813690cf25dc0bc48358f9e54da3dac5a702ae1f2c8a783f1046200ec56347258e06319c1a346eb8eda06b4975839d07ae27a22ccc8912b7e0d1a281c1630b4a15745178edd179e0fe40cc86eb21a90efe0d3951b0246451a1abc20319050c762a185911069046654780b917ba05e42818bd51392046458081d916de0c640728724826f04dc0bcc0d502f24cbc45f8c8701520c745708b07001e2c0218ec1790fa2439c99788bf063a0fc41ab836f16ce0c64b09435797ca2dd218ec1790fa24814add84ad15da22fc054831d17c24a6c54b431d82f21f44873932f01520c745398b66863b05e44ed95bb095a1ba418e87d1122a14bc29585a1015205a438a9067262a0d9c48c814110ce06f42c4858b0f661ed44dd83ab282a0d5a18ec1790b423f6c99788bf01522f145b4800f178105e606a89cf01522fb40bc859916e505e60bc8141077e2a4c844890f160a27444e980a923b6058c5cc84d3095a41cc0be87e3177105e61df8a9313a2274c49b83bf152642244878b0513a2274c054906120e60eac54d8b71017200ac0bc921d17720c740b4836f0e2a44348334b71877e2a4c4e889d30dd2489c256490f921e0efe06a8b71160a273c1df8bec939f27444e987cf223e273c5b94b7196e22bf45b94b718152210c5f68599801e2f7a1dfc0a903ae2dcc1df90b324ae54645e18bb9095a134c1b787150dd216643af92211236230464b877c877f03541df835c9607190c95f49cf8f9e210c58295372889210e42187cf02ae453c2b483f104621f7a1b4c70106d1273638d88a725a21a542ea82031821254636f877b1f4112b64a88be701aa4cbc2568b7092a32ea45b889cf139a2c0c3c0918517ae03544a8938496072fa40ee8b0297d32ea457e8b70975303540ed8ba90f0112b60548be7117e12b45f44ba9939e02e44e6938516e20764a528b028d770bec35d8b24973b0a0413a8f311e6e1cd478f4b83900609cc1408f5c96b755dc5ad8ecb04f63a125adc27705063d72597cb2f1f0e3e443518f92965f2cbc35a86a91f2d2cbe6248f88964b520c35886bd20891aee35586c320751abe35786bb20892bbe13d8de8958b33a498b827b176d2a46a0e862294ef02ac4e28ee10b1903fe6b08f6481cf182c07f40d981ce036228fc12309ca205a189c0bd06250606597851f03022b12483c63d252d03160628c0e8b47168c483431386261f2c1f885a7053248524f6d32113da395237fc1ad0735148e05f85228bbb17945ad4313ab564ddc18987cf1bdd0c4e18985a502c602fc202c1ff158d0c4e18987bd28ce29dc18984050bba1bfc5d487bf06251bfe3df8b608bbb1f14189c3130bba29da189c5dd062610145928a9106262ea454883130e2a0dbc37f81d7174a337c5ce4a91862610145784a77880a2bca189c3130bbb0f34ad44313880a2bcc2028bf7062607640ee8a770f020dbc5c14313862610146838c3114ba2bbc54884e1244607fc0a085dd250a5332683c1db0f0230c453c81db090e29a2618c31318a1264e2d2948b2aa510168a78edd1522558c4f9831307ce0fc43d5907f132655041898a9103fe54442ee8404906b19bc41a9382983f38a41364bfb8d6a3dca202d4cd0c9210146184821810220825c3c34702720d02572cae5170e2b945fd83b3183d2a461e58a9099cb164c2404ce18b26164451c46ff8dfe2a0257acda10216355a542caf5150a2ea257aca7115ea2d8266fc4d9213d2fde98d81db150a29c25c1c5950e2a1ba4240939f09c2) (ReplayFast.packedGroup 6 0x6ec82d4a45990e1f6a196c1570e4a0cb43204a438002290c13982711991290e67d8277198d290688080a502f1232ea768bbb04ea232c7f84a3f96660e7c5b14a3599420e7c6294a29808248e2512cfc10e6a400250cc27b1e1522de45b8a191f2122de13982811ea111362268a2504f6464445b8f64944b3c5478387351e21288613d8d7a943309ec788487fa1b221fa509c1ff067d283e4ef900c941306ecaad4a019ff23a9c13f8f7093f7062c4f4d41f00e9277632f85ee80330064afd49db8032489a4ebc0192a01273600c89cc8b4700642d145238032148a076c01901d9274e00c937e8a9300642a44641803219024e8c0191711273e00c8a9c895f006425749cb8032305a4e4c0191761271e00c93888b8300642e049bb803257d24dcc019193126de00c8c88936b006473949ad80322e8a4d5c019175502d600c80b4932f00644cb49a9803232924d2c0192259267600c8c9281df0064077499980322bda4c6c01926b118ee00c863a93130064ab640db8032036a4c3c019215525fe00c8e6292fb006450049798032447a4bbc01923b525d600c8caa92e700649c2496b8032475a4acc0191821050e00c8142829300640a4494d80324d6a284c0190a11251600c8b1a926f006493a416580320592151c0190545243e00c91f48e0b006438248fb8032512a45cc0192515228600c91e090f300648e4486780324262431c0192579212e00c8fca906b00645e348198032481a40bc0192389200e00c90dc829b00640a647f3803245b23dac01922351e5600c90908f07006483a473b803242722f7c0190bdd00ae00c802a8cff22a467845ed803245222f4c337072917961399506889b3e442268f66874f17641d345df8bbe3afc13b8f508bbf0a0c13d8e7e8baf175c7548aa91ee5175e2eb827d05063e422ebcebf05023a422c8c2731ac515461898a91015106de00c853700be06dc40c802a898b21e462f84c518e1152e8e394388a3f41e438d87da89bb15a43a944cd8c0600e421e93472a61121600c848489932d545b0435d8ce20d72243c94906ed1206037894906e10ff630e80d487f722a446085710f050fe6339867118650fbe6268b5f18a90f0e3398671189d0ea6665858c86bb19cc5cf430995a20c2426484cd15990c265688ac909c2323a172cf5d1e020adc829429d8eda2be2078c11d025603c2126ca1b0b7505e614e8623015104de1cf8a4a816f02dc0544123aa1602a2060c5a1267d02f62e8937a8133544c0544029803207bc96f402780324172010c0bd0151006609b801901324f3c510809907f228bc010801907dd008600c80c10132048c1fc8a2f29664f3c298956102f1006600c80c101324f3c01383a880330c4c05480c101320fe451794b30ab200640108989131a152ca6a897e8043009c00c8099296615642988313015202641fc8a2f0b5e076424080211355009e92b80988043030404c81232ac226b42a594d51349006604c94b307f228bc4cc8531024600640148027004207744b9956103b226e209bc09907f21c2c39d40c1813217942f485ed0bbe175c9e78a4c813304dc04c80c114521f440608099049a1374514424d826e4ccc09140c1813200642f280270bae0934189867d05ca0c243df848701810c2609b83c312f90b963e88136849b0b941e1824d14490b9618482e5026e17a41e185d701321c3c2f28a130cf6147a172c2e506130f0c18487bf14490c262eb80990bca19ec2f483c30e1e048c00c83fd07f6009c18980a92932402c18482691eb609cc7cc93a301810c262f6830909b90b9609b85e90786175c04c870f0bca19ec2a882e50a3e0d72172c5d70132179433d813702460fe400c83fd004e40bc5ab84e320f622e440b82d905ca08d4ab845518bae02642f2867b026e17a41e1870f02460fe42a8835d0cde40bc5ab88b9141208dc7cc45518bae02642f2867b026e17a41e1870f0a3f0c4ca4c949486bb0f0c5128a1917e2283a09bc099026e28a41e18a2514321ba450995470bd2175c38785e50cf61f6c8974137824604dc1ae84dd11420ea21aec31306ba526426e83fd07f6048c9d185e50626009c2f68099026e175c33e8487061209a43ca835d0152177c010919505fe212c1118ee52a9e0adc27ec7ab1f2d121e18980a902460ff42f283fb004e4e8c56f8404889b1cd47cc435d826e026452885910786290418980a909ba0f0c52d85ed06121e54a518a4305fe26049c184d5146a238428f8909089905e61ae83a88133121c04c946b02f226a41e1824914490d762a883c328be26da0bcc35d28d6121c0bc43a98786295451f89b486bb0264091835d0d360b121aec1230f924ccc1ae859f0ec21e6c2f285d70cfe09bc38885df0786192427e83fd0b1a1dcc1fc829b053206e474a8f951ef6399c2fb83a8890f1f2c18985e50bae121a388c59f1265026604c85df0bda17a42eb85e5149a1ef450981232666137600c8027098502663de83c3024600642f285e90bda009c2ef85d7149a167c499864926662f2404c84c38626030204cc019004202641e183f9144a2864507898712b218dc20089dc890f19fc86544038b4e32fa1e1c3c3017a02a41e181230806146438884dd0986121c5108a13141e28646708cf123d24532388c4c30ce6284a26ec487026d130e26187bd07e20f0c09183fd07f6)))) (q (q (ReplayFast.packedGroup 6 0x131c1188355032a0a2418c8d2b03d60c341f282fb062649e45af8b630f2a219c0de85a126e62cc42928b51162e2d845728286898f08c41aa819505120894119831903d60f943de831306ca43241008339123e42cc5788b5f0b42324a1fec10507f90d5611283e514ea34ac1f285e907ca0c4c023831903d60d545b1886686ab0f946958313061a089419b833d051208c43de88510fae1f648a794c921fe131c78d89af06a9214618c83131a560f9414482310f7a453c57887d51a6d0a263e5831907ca0c4c021828916c65092144cd2b07ca348c2d7823106320f9417d8313229e43fc5fb8a790512214498f4d37a1fe3e7a695c31924cd29d619b8364857f0afc0e2810514e9349e25c830920fa0602127c157049d0a260f98313050a0a24122839f14f2348e9b985e92639345675c82832069341e57b858c982314dc2998501182133d6296853100d133c60d69232992f325c7514aefaa1237ec1418aee99d30c245b2cb6519d209ec1418e7c99d33d2413b8eba99c3358c13d8d6e95df2bbca844cdf8c1a23f2666cf59201209dc7634c6795fa06b46334cc986ba19cc338930321fd32fe49091fe8b3b13ec2ce8022995b25140604cab99560b12652cafd194932ae34088fd0c1a1982652c5df0e6e2d6a5cdc9c50722008a430cec904f60a0c741472d8626485487f45df8bbe39c22d5c8610e5a16aa12acb9b1bae3efc3988fc480472714133825504c90056011801510f9326687b8f6c992f325c13d82771d61325e73c82831e75324e3ca81bc991f02c49b6817899134bc491d8cf098cf06f40208ac6842720fc10949f18bd627c218ec7c306390ed63de83b4978b4ef40bc4bb9aa7a2ee24e1c0df138525be25d896e96ff07b45e249dd83de27724eac04313a917b6043807b0f2a17b40de4ad383e21b5c2f74a9f8536271e502943d0ab2464c34047198f2a16322d5c5ab0e310a1e1cf828681ef03dc18944af895e271a541cb7f15a62a0c0658a9e98ab15f46a846238bb207ac2f3867d0c45314e4b28c62989f43543c04c4da9921e02624c141018130ce6e88d6498630004618827304f63402618ccfb04ea346a5eecbdd1b29083685e820c9843352413d8d46982f1c3c1a24c1180d200aa607c43d088e360c13b8d6897db36ac13d8d7c8b8b17145f68e7505063c925f6c27704f63a725e1cbc3198e33341408cc897872f0c13e82831a012f0e68d827f19f528c651880011a3609e466448cf8b0616045e188cf1a2d2a9e5538bed195a37925f6c7770ef637824f8c8030edd23fe47f89f097cb2f947c44be982be05440154be782ca44ca5f0cbe717d22f846b24be984fe0a046b34be79b3635bc13e8db897cb0a0c7474be18506364a5efc27d1d692f7613e8d6897ab09f47594bc982a2057c0144bc7866a0d12567c64f013a2b3a5e2c0a100c200aa5e1cd350b19277631289dc9783128c32e4bbb970207ec5c245538aa61d725dccbb90d621af48294bb9a07e1a948204bb58f022ac42008ab297631ed43dd425180c209425d5c4d118bd2ea643f8828974f159427548b391662e8e26a8bb4916701e463447ef8fe64b4223ac47518d1147e28f92ac8eeb3edc37a88b30eea1fba5cfc7c104912e6609f802a82c3058427d81651372018c4dd46ff8ece1bfa5c4c65f04d528665c48a191efa09cc79d4a19850228625c4cfe71e5609d47b64b8383d621e2597c65f04d11bc630886f0964b25fc0e646bb965e1aec35b8b2496eb0cf419c921c96e7277c691425f84be2dc605f848496df1f44873426f84de4912528c26f14a128a61378a2896db09bc69d4a1384de576a054ca130151106e137841a8be709bc2f94b6984de2e9a378c26f0de10e9e13783a68dd709bc3754a7784de29da5b3c26f19e9168e2d180a88a47148c054436984de0da212cc259015117762ee80a895972b2c0544313862602a25b1c26f24c50b5613782d4886309bc2184b5f84de50fa319c26f0c65026e137809a885309bc21440f784de03da5aac26f192d1ca613787288b8309bc2e04b33a91202a258dcf53015126ae4d580a8960f09bc6ea40b5816a02a2582c26f1a812c061378c20815f09bc05741b184de06c257fc26f22052bf6137941c94bf09bc52f456f84de15ba0aec15d01510856137821490bf09bc42f4aad84de2ab20fec26f03f923f613788fc95f709bc92e4af984de34aa4ffc26f13fd2bde13795b084cf09bc1334aed84de530a4e2c26f13892b8613794e495bf09bc927457784de15da568c26f2b392b3613792dc959309bcad14ac784de4a4a554c26f2b65243e48780a8953b09bc9d64a9b84de4e4a54bc26f27212a5613793b6952709bca2448f784de23da548c26f237923a613788e8951f09bc88a441d84de1072544c26f2171081610280a8950f09bc77046778cee02a214dc29b01510a5e14b80a8851f0a3c0544295852a02a214cc29901510a4e14980a8817f02fc054428b851602a212ec25d0151096e12d80a883ff07fc054426584de099218dc26f06350c2e18580a88d0309bc340426b84de09aa134c26f04d119e633c80a88cfb09bc33e419f84de067a18ac31501510c1e18380a8817702ec054425f84be02a2383d3b10e0e524a06dc0db198929ce01d80411b72061c72e4a5b928a4d0252ad1ed0031294689193cd0c1a23f420f9244949b) (q (ReplayFast.packedGroup 6 0x4942818780863f5504148c0f7033a076449f40f792ae250c07b829112d903de189831f01ee2da44a7431f833a42cc4a581a70b5224ec27c83f5128e14841e683bf127e296c3c0851512e2246490840f78626091c859894b075a0a7ca8c83cd12e203dc1cf8f2a852324ec106c7cf12f106764ab8969033a2dbc4a5419d92d20fcc27c83f50b4222fc4b695bb0f02151c99791790fa2250c49f9205225616b428a895b097222748cf404787460a44023833d0462067411282970c22079c0f585330a6e083447e8681063e052408e8068863f160c29985790a5621f45b185f3210e13b42dd8c8c841b14d414b85830af208343cc86f10f650a461488337074504661c0811885230a4414a804303d616142c185010a6614dc1ce8225014a00ac1188069023a2d8a148c295046613ec0f390d10a6a14ac18f800105220cf43a9859904f6344468b8d1f0b96091c1188ca9297a089466a45cb852a0c7c000827b1a1a08cc68b873509f6079c8688d11189611141188ca88b3314d429582330ea6160c2bc879d063e000427d8d0911a6346c69f838118ae1ddc888820d1a850a4618f8001046613ec0f390d1046253d42cc8d2f1a1e33046848d35196211140c5829107022caa2ccc29504f60a4218fc295008607ac11280a514be08c46084291846613ec0f390d10a6a14dc6868d111a0a345c118822529ea32a430a836b19aa11141a68b1e83cf079c27d889083cf07fc1d1804703d614cc2958291063e30c493380a503ce047c0948c11045211c218fc5330a560c7a148c5330a560a4418fc233046211c2148c3a3066e0cf40f584ff0522344468f8cfb1a0a0fcc2ff86d30b3208d418f8863045232a468e864b19aa20fc190459987460a44686833d1a3e14d48988611008e07ac2c185810a6615e4295847108d6345c5198129044e23f439a85f3197612dc93382f315050a461d1830d0c22011c0f585830b0214cc2bc852b052211c42358a330252089c47e85f3096e499c00082f304e6270465c429187460cdc0f585850b0614cc29a85370a5608d484a831f045211b414889d500020e74179827319ee340c66995ed19720e041618bf283d302dc01541e78a6614ac236823508d507960f281e703d23b4a2c8c8c70b223b3c39b8ec28b231cd43998ec48b1f028c03344a388de50f4485842b11410ff66b682771b0d0fae619827d09450f961fe83eb07ca061c251c5911ac90ff61fe84a3030e36a2251cdd104e235fa1fece39030e359a1f5c27d04ee4d921f2ce3704e638d2186c313061a4ae4340431787ce028c1f5430d861a1e3418b83f086ab32bc000827319f90c5e18685a7062e06f40d4858522e21e34189878b0632203402190e729b90c5e186878d07d64bdc306831311fa1e2c2d3804103720cf419983170cae32bc6768a1b0a662dcc000827706aa049c09593a308da1fc4665435596c6349c70f8cca862f0c4c3069550861b1a0418942678f221a020d8c35d21fe07645aa40f796d206c2051c319041a0c341f283130fa203dc05193a104ce509483085310a76445c5b28b63030200ec452426787fa445c64b8b6515de07140868a8109aa29f2051c5cb06260c3425c859901ee099c3e8820d07ca0bec3de93a10f9e1f5c3ec88510d0e128c1aa80a3222e13cc64b8a3115de163452681c50b1e0d743658905118249dc542831714f10d5618987d7274212e488b887d0076022c0208355158a2bc2428c7bb0a72421c25b888310f91f661fe83128faf509483084290fab14f43dd45cb8b0e099c3e887a30b9617a6050954c8b97162c2be81bd0082130a2ccc0f707ca38c2263c8b9047d03de3e8820d061a0f9418981ef138a02941de8afd051a2a1c0d685d313de131c52d9425128a03dc04d8599068e52e43a394f0898f0c4c1868267138a0ef43e8954d07fb2d7cae5426786260c341f293a10fa2083426383bd15fa50b41338adf0a5e14f40dd819907f9131e1f283130fa20834263852589de33a2263d3a1222d0ff642f84ef061250945b28cc918ce026c712901d03764c5c1fe40c5818a2df40648ba087fb071451e4355950a29e4579931f0a9a24d447193c2857f50d454242b3835e274c43342678f764ab413342899bb636dc13d8d86850f01440c6834f06e2225c105420d841a569c3c487910fae1f543c683e5050e08c4119831903d60c4c0218a5b229e2bcc15982891a1a2032159c0431a2e2032144c7351a3e2032143c20d06261844aa886572b4e1e243c887d711fa0c641f2828700862d8c4068d271c3e3492143c20d2b4e1e243c88d2b050e000418c831300862032143c20d2b4e1f5c11883191a5607ac1f2837d14b61bfc8a78a78841b08941188233063234ac0f5830d07ca0c4c1438ac5067a011c106828904f626fc1598ed517da25145b182bf1bf10ace189818d1b16361c6b8873516c60d3c1b98d4710de43642e5428985123ee40c68db08513011c0f582891dce3efc6d38f1f056652f44778fba851306346ba8d7f056625145b18d49038a19cc5bd420d86aa0c4c144820d031a377a1aacfc9031a371a106c313051206341068d89056635e2144cee91e4a36ac7ea8b6307fa383a106c18d1bb635e439a834f0c3a0832143c23106aa065418c8d2b03d60f941898201050e0ce41ca8b5f16c61e5443381bd21de168469b42878402) (ReplayFast.packedGroup 6 0x1f461898fc11c3643ca33ec67d0f011e4e1398d888f07366c0c68f668e9752a40898d9a8e730a0413a86a51e691cc672382731ca11ad639488b7050209ec35a8f0e8e531ca435e8bfa8e533fdc35b8f708e2f3dd4378c6c3200117967ba90010d564022226c44d0da62e742f28a248d2b464434a8f988da7464414082731eb51a5613d8f148cfb55bc5d245d583b6075c5ac44c782360b8402b89e288631d2c29f43db80c2572a1cbc0a32aa90e3635a86c31ee90e0e830942516d214f447b43698eda2bda17cc5a7148105f60be8b90842714fc9ba8451125d07561368397262105f69e88c76801b1b4c0064121947219d45ae40e3a24e15d206ec4d51755035e1f98212816b24dc0cb408980a20e349fa401b9aee022400d81eb040207fc4b98369016a2a5c37880dd01ae03940158b830f562dd4af3874f0d0213ac3f8823321fa52a205ac1ff03d61c6c1ec81b313fe2574a5581d50672197c29889ce81130f8407193510169006e01080890036179c0be401b81120da46bb801b024205f608e8a5482430c640f684f518b60e9c5ad812705f1006e04481ef151e2a5454d801b00260f644ae812102fa0cc4263408986d20fd40448a9d02f10226394843115fe0e9c4ac8383047601f404480e502f902d637883e1246a0f6c34a830f113606bc4cb93ab0baa02d433e8179014a2e22378c1eb14a905f690f83df02fa1e0a1e3c7d1078d1ae67cd8f7b1d2a0a0c010462f859a2d3c3ed4615820631fc0ed8b972b0a20b2077c97f01dd17fe1718a9c8b671bac55444cf899e11d623a8b8c8abb0eac9c08c0a8aab2d043df8b428a9f07ac0f7817887f7310c0ed8b8486cf2cec25f8b38863f28045f2828104fa3aea092c12515762ae428c87810a86277c2ca831f15664e0c1fd88dc863f19bc5594125863e2aac3b9855515461c544ef8ab9024a0ecc646836f034e0d9c627412592aa04942d2855d254e17aa092c75f0f021ba40928935032a231404b8bb522950c7e4ef8ab912aa097ca6a8c8d0f022acc374868d2a222ac20e9c6530fe506de0769595005502b68b48a2f13ae525a008c0790b4e004464681a7076625541d181d30ec22a8c0db80b713722acc5d180ad063e14ac28084fb1466274c59684ef1a5a11b45da431f9572164c5d187610a9e163418f8477157630dc38a836f155e4e0c36f88dd0f3a22a445641b78b4e1d842f94137836e04d48ac401195660ecc6468013002225540d3813705462af209bcab90a9e2ae405f8b69026e2aaa2aac5550c5d06de3b683d922b206dca12455582821cac5618abd0dd22194845891b02ae0ecc6469067034e460c551407980f2152e2ff8ab280f31cac3ed8ac3157a2ae42a586df29aa01e43c0454b8aaa1e048b4854a8aab1cac3ed8ac30c2a2ae455e80798b2a153403c81410aaa22cc2d9455591ba237c84588d70a0e07ec1ff8aa30e2a419c5f787390766322c5584079957201e4911454b8c2a0ecc2aa81630b4a1cac5618abd1572431c28d854b15620ffc65193c28c2b1cac3ed8ac3157a1ba43c081630b4a431cada854b09e642c22ffcabd0b3619bc3df8aab0ebe25542ff8c8715722e8c2a68a4b0b660e7c46e88c1017e1df44c987e68bff2af42cd866f0f7e2aac3af83b30aaa17fc55c8ba32706237445488c10efa1b7c37487810b4a058c492851a8bff2af433787bf0e562aac2d783e90bfe18bc06045ff8ebe31248e645eb837a2f3c3ca430b84d60c2c13645d18f9251f22e5c0ed198916a61eb8e308b3b010c5b145998ece2bda2c7d01119c20a0c13b8d888b0738546f88c21297a38422b1c1ef04c61fba290c1f10bd6305a28ac9451919130e8368ccc87f3169c9e68b6c8787028c18d435d87860fe41d7835c878f145477f8827190e0f2c1898d770986174418683c70a424e342ea956716be48148658223152208fc8ff93aa8a43080c261425584aa151c13d8cbd1eaa1ccc7ab44c38a42009400b84c31aee547c2b18c188a4314842b1c59f061a4852290c52107e1151e2a390b51fba1cc47ea45478a8e415439a90488a8f1cdc39990468a43245429585310abe158c2ab8521104e151c1898d7707960f1c895812b09da2d7c5488697044623cc11f4547aace35dc3d98b230ed21ae2290c9150a560c4c11282330086272418c887d0b42416c3d7831689f308dc3aa449b978a0fd632f865302f10efe3748c4c8767299c106c20d07370f2c24d420d927a0e6c1d9820d14cd0ece1cd8a6f14ce4cbc536854d265e29b418983f514e224f412f8a65026e29a212fd4ab07b22da412f439b877e298417f8a5d0766299c051839b09f2559c28ac52f122913e60518a6107ea29c453283b1048e1d7c1cf879310ee24ac45f8a6f09f204947f5959f0b3a1e021cdca6701460fd45388515073e29940d6876d2af60f041de839a8a2b163c53343b394ba29841fa8a71076629943c9887b109a0fd45388a65073e1c5c53043b394ba29843b68a67078214541d98a6327022a74718451587820fd453886710d023df227cc3f50f7e29c21fbc94503790fd653387cb061a432a1dfc31314cd0e8e8c28c8c854f02dc05f82a6863f1f1c38d94fe81d303a405b89b88523015c015419d8b0a245c3ca40f792ae0a444218291063e253c438819d12da0c4c14880f709f20fdc4b885950f824ad43af839f1256))) (q (ReplayFast.packedGroup 6 0x435463c868d18c217fc55d81dd0db62d022ffc1a721aa31e451180b910f217fc30cc8dd11820f64010950f188917fe2a18a2327b2566c25c85ed98e655840728b5289531ef43e992b70fa61ef486585a714461d84306855320c615b42f684a88aa7288c63e87d32a0a25dc5a081dd186d12a60108157253a23f43d943ed947631da17cc3ed05f21e5c3e9871b0f6617fc10642f98f2e1f4c38d87b313be12a434a877705f251d440e44a98f2e1f4c38d87b30f6e0be418d43ed8f2e1f4c27a876b0ed2267217cc7970fa6277c17c812b1db22d9443085b10eee31fa17cc797041a1f4c17c875d13be1a543bb85610fa613d4ae78c472bd2009ca1842f993be1e5c5eb82e305ae1a543bb914528610bde2a987d28107046c0938129046a153c571808305ee008418f81790a9e02cc8958b5505f22a745c4829f05c60fb47f48c691726037463f8749038a2a842b685531c650be65dc8f970d5a1ae217bc083024e08d417b854f01662e1c4c642f780e21d1c3ed8713197d020e093854f15c6008411a81790166169c1fc82f90bda1ef40388747143e00840598235024e2f0c0bc819f0252046c389906f088218ac3128a1305ee020c25445f9962a2e2a2eacedd004d15ae295819e804715fc2c281ad00451526020887c8a53444c51681d90e3e4f4228ac6930cc9143694194fc89fb25fca5a44f19d02223c743429180760284148420d841a1f4a269c97b0d821aba221c443209a41243528f94855f0abc0e28b7888d30c4c0108c8c889b197c2a4444393ea3e6c34f86b71f3910e67368e6f0d3e39aa20cc5d90bce19ec2a743f78a5e4aaa1f3ce511c9a0a0c71b43cb808a2b1a1d7c0b702ca17aa1cbce3b1c9209dc72f436d89d210621a9c76f0bdd0c9ea3d8d6a841b0c9c3de91a50ed255ac32d8353062608340f5899d234a162c2be93e286a71ef48d2858b0afa06f46bb91a70f7a13d419391a50ed255ac32d8353041a0cf44ce43539aee469c0ab84f500421452193d1a70f7a4694ab5865b2ae619ea106c7bd234a55ac32d95eb142635dc4ef91a70f7a57ac0bc8c97062e0834193835318861f0c6234353abd6469c106839f172e0ec41d78c09185e2664234870306d90c9e8d2858b0afa0fda106c9fd073e289a101c1e11b864054222901a83c307846e08447202d078621f84d2838307bc311416b92ce2fa2069ca891a0d034629792d0800f034400380d281db34f469c8cff0d3e340a038c0a307ce01c4189839707822bf2038c0a307ce0f3403840d7a1aa2242038c3c701460c3418980d7020603b4038811b025252a404a8179046a089c38b88b70d864f2c7898e071dca027415a80530c3a033c19390ae80e303b4051830d01ae529408183e7062601c4219816b0fa23dd468c8f331b72063403b82ff0fee1ff4402882503c2077c1018b4d2952047c70b809d009e070406787cb294a028c1f387bd18a20f2c5888b190e9a2c2a0b5c31301460c3406b8071086603b4a52810307ce05ac1398d89041a01dc17f87fd104a07841018b4d07960c4c3de8b111626164c23c849311522374acd87cb0f9e0f042a68a3e8407577c2728b1109aa52a20b5c31301460c3406b8071086603b4a52810307ce1e0c7898d9b00ee1ff441281e102d612e426a8b4d0a1a2c441238c51269105ae21981030626028c03b87f721ae529478994a9023e381c1a984fd0f960f2c567839f163101c607680a3061a035ca52810307ce0f1c0bc8313009613c40b587831e26366c7c2803304062d145a384d52952047c2758e07092e027402780710fee20140678353857a13f2101c17900963e140198f130206111421f8f91295208a408f84eb1dca381c24b8051013a0ad4226416b814605e4025810306261ef4101827319de3c946758d89041a00cc17f856b088a10fc21c84431ea252a4114811f09d63b6c6ff849700a201bc3fb90d9100a082c4d980d302d60d4c36389090a5115aea52856a89e3028ca5283130fa23dd46dc818d05fe13c42b5c3cb161d13c60bc804b1fe200cc7998103088a10fc80094a90452047c2758eef1c2e125c028809d089b01bc51580ce841b3c940c68d8884073fc40f2c2731e8903b606b830d014605e418980ed046a04a435a40ed81460c341f38313078e035ca5281b101da169c0f2872c81db0c4c14086a504ea1eac79a40d781460f9c1e3830d02f2153c18986d30f9e2bcc101867d0d2a31442268a79045208d40768671150a169c8e0879d0eca1d8c93c881711f6218c19b861921a2035c39c81e581460c4c3ec818d1442364a06bc1e5062619a42fc80a307660c0c2ea899b0fb21b8c06b827b1e0a3c341a683f3193d035e7848f631b263ddc7b78247069a014406b40ed86260c3405181790da60f1c3e78af30cfa113411a83e701da1f447ba8db90606063410640ed862605e4579844d046a314453c820307ce153c15f85a723821e743b2876324f2205c4318151066e189c314856b2a2a45ec076820d0f0606343c940ed82f2010c2a783030e96114c27880a101da2f6233ec31301460c3436983c702f2010c618833d0672314433e85a70f0e20323ecc0a306261f4413d8f068faf0a0413d8e3e8cfb2a143388a79057e54547ba95cd06060eca2eac5d50cf91b4e1e380a3061a05e4189914f2a2208d427981810d6a52a234ac6d30d29) (q (ReplayFast.packedGroup 6 0x20947e0818d03bd03567ba808300aa3bbc05d8f331b72038409780d50086153c70b80bd034a3fc41b68a0f00e21eac7f38867055d06967ba808300aa3bbc05d8f331b72038409780d50c5a1a743b5864b0972385c027809d054a040c68c83f30066111403987f70ff2435c40287dd1126094c12b80cf019a071c2fa81a5038a165c7f388cd0f561d7c507851b07e2302206ac0e11c2e013c04e82a50206125c27280cf0096201c7f887fb00662f3205dc2df1929020e02a8eef0c5a3dd42a780e11c2e05e41fa82df014a107405d826d062613f404182af29960f4c7f3408380aa3bbc0bc841d062602941fa82df04da02ec2318f750a9e038470b84fd025e0abc2738fe70f56283a02acf7501c2385c06a805501063aac2058031007236e49dc8ff0810701540708e171eea0aac081828f1e66172487d405581aa038470b80551b7208d40bc83f514262a7409491e705c63fe42b98fe700e2071404a8b8b09b6020a02ac0d501c2385c029810300d604bc86d8ff100660154245806e80ab0354070806b025e436c7f886251c2e3dd415587f7110e01540bc83f514260e3454e405581c2385c0298f7505561fdc86c820b0ffa21cc3fc889300d608247e0818d069a01541bb8fa31cba1cac19c8daf0dde402a182c60715a5015630580e11c2e0aac029833d066e402c7d1834d041620dc41d883d21a621cc3ff832306e6001439593b300a903560708e171eea400408183051e66187406a8fe70d821eac8064305a0023dd4052865f01c2385c3f490d910ae20ec44582ab02060c1454e826b071b0b8c1bc8fe7038a0eda070c11f01c10e2602882ad1845038607083890e261a1494d438981c215cc03883890fb6169c3b0879d0a8256fa1c4c57300e23fe41c480dd0c4d0e2608e8ff91eea191c37840e1823a3fe41c6900101c2191c7fc811d1eea1ac4804848f0c4615cc038854f1a361f6c3d587a70f4620e452d89031fce0e244b589c3182a302a070c6231ff204747f880e10ae5189e10f8c6881c301c42a787f101c2228410f8a2c8c473fe408e838d20023dd435890090e2648940738179152600822b9d12b141d122e0c68fc087ef012c44883f70915091e12382ff1e122b447ba451b8b3e43a466f85d0885f07bc3b6859f0f9243a42e8860d12fa50b21dac07107e10e1e5218a2885fb13fc52181ef0cb217ba137c5a704de161432a867700d2203401d81a7061a194c8a782c5191901a613781ab0352004c32985e7017225ac034886d05f901a632c8013025204ac33b826f037201a41f285e7035225ac08f81ad034e0c343298355870e453c0bf8c0b07c63a2c17f8b0c80d3179c13781a912d6004c08f8129017206e40d681ab034e0c3432986590caa178c54f80690ca60d5417ec42f05f90d5632994db05fb0b142754069870e13a44368573076a0cd460583e305fa1f5403442fd84520d0c4ca878d2272336c033426f8b4e32bc009826f023e04ac2d381bd0cee194c32c85331486536c0f3833d0cc213aa137c5a7037a010432b80130cee194c5b182c51c3d004e9168012849b06e41264119823a049c67a40138cee19542f385a7023225dc0d38b5f0be6004c151411982320c34a888c8d02325444a9a943d0caa195c18689030ca64aa433b85e70cce02e4059896b012a21b44b3955d125211b4295883914120ed4137812f018615b41248b7908ea0bf45c7426f8ca6196432a823311ea09ba08cc30d0cae19dc32986550bce174c2d38a051206060408c81f300860d544ef8fff1fda344c3c68f29195e2824406851b1ffa26340d38e59252214146b5818728510d5608c804303e6179c32986550cae0c3433b86591206060450285a70c4e0d542c281a7035606b43ca880d131a068494889671ad60ed43118f4f1e8239143c681870c523d32311c5e70caa194c18681190b4e19dc32c8657120606041aa81a7035a010c2c2880d0f2a259c1da81f3035626346b586272522068450285e304e6188c3c6865b0466089408e8cf506860cd448f856d04922e141238b788cb7393c7c08f8d0a2e18a6282942715d1188e3118f8e876b1ef44f083b486ab19641aa8cae8c4f195c32c8655037228241aac04706a904662f386530caa195c33b8659120606042d38627023206e43148a088233189c2f386530caa195c18686770cb2240c0c08a050bc6169c32d87bd0f322c84380844114a21b9c19a81191e961a9c7a3411984ee3acc08c8e968cb7179c32986550cae19dc32c8903030218643c683468c530ea413b80008c4f179c32986550cae240c0c089df1ffe344c3c68a09068d060606d80b90301036e3f880db0301146e27d8a090a35128e481886c84df008434081270256047432b84b3159202cc05c86230fe2128c119822d18220474010814904de240c504857329b9188e18680210d02169c3cc811d025638ac7a78d332082186413782bd06723ecc5fc46199d7a3ffc13b8f4e8b6316c45b245ff84aa151c39b827b197917b654e8b5a8aa700cc2fd93d5081105c65118c7d18d605c405c8553097212f42f6455382e2288c05c887912ee320463e81a721aa31e463585530c324f6226bd50f004105c663e84a9157607745a095051902055c0b881a718d6135c86a8c7927b217fc46e86df1152188c05f808d1fca57ba311d28902ae2d8c59945ff834e) (ReplayFast.packedGroup 6 0x1eac90687a70aea04940ba805305d62d2a029c7a714fe250429f403592aa32341d18a5b024a2072014c0291eea00d4003900900a601cc002933a80e700a47ba803500a600a47ba854f000e402425380730182251408882ed05de36e2039c053000e402425380291eea001405093e5022236e2029c02913ee3dd201ac10b1c2d00a6039800720120ef479980291dde001401a80531c2e041415a8db9046e0c6c8008fc105ae18747f390af038a0d3c41d888b0771014e01a80072012001457c403580523bbc0039009006a36e40298ff9021a385c11b90010c3a0a5475585f705b2001402b95cb26aa5144419888d00ee3fc426f8fc120023fe40868e170076001c80480050c72138435f8a25201a402c3098beb010649340ac92988107025ca688c1b0f56423a03bc4d90999014e14a800720120ef4799800500a6385c3f58eaa80a7015c16c84a726a900d60039009000a346c08981051ff2385c99d8c390b6e4812014c007201208ac6dc80291406041470b402984562a946dc40078052001c6dc8f75022200147e0818d229e0eca003c00700521a1c11a85e48053001c014800524cd00a67998007008600a46dc8005046608947e0895f1dde063402882b7041e20f43ff8035076601bc03b868b006610cc8688ff0806b00140828e17014221f414a40298462001e01a81790052001c0028d1b010602ac0448eef00a602fc5bf4053961212941ed81af0da2014c0dd921c811302ac0418007017636e404489f2817700d47ba80291d560c8488280ba811300d404180ab000e153c7ba80891fce0ab4310817900523aac0028d1b00ae0a441778497094a014c21a81bb1fe248740f1838b1052533c46a864b0d2102261d580891b720a440d789f28157020c01a81790052001c755868705ba0b847778fe7015620dc41580cc81573dd431082a91f810226088881a8107001c01a80a102f23dd47558005007a3fc401c808305ba3bbc04d8db902220e24539887c81073aac0028007007a3fc401c81791eea2bb45af95cb07a223a45b1809b1dde29cc6dc81110711014e05581c90722307a01ac053006a36e401480071d561a1c0028d1b0142020c18980bb051620a44198f33111a21fc77781ed00c208b457583db200217dc30d8a6b201a022431c872b144a402c06787db0f1e1e1c3dc8ad526f1033e80685b517d2243a044c0a1000a10cc2228ff1008a105c5f384f281070014039831a80a73aac01a8db9006200a40038005053e0b4477793f9106e20ac05d80d5007b01145b14035819e001c0028035014200ec43e40359d5617dc0fb882904563bbc43f80888053001c0298db91f82015c7558005007a39748c4803501061e7c070860106a2402c3018ff108ca4f1401f92530a2200a40b7819881c3014c6dc80071d56397401a882f102a573414885cd1cb9020e0298db90d0e069436c403d9f82014c6dc80e12002061441481a500a636e401e800700ae08bc0148eef026204e47d1834d046e3dd409988370106434c2e3418581c240040298db921b208bc7778fc1000e041c19d8fa3030a08dc7ba41a5846e05e2083cc5b170e0a42070c6a91ff1020e01e8eab000a2d8c0fb40538f3e014c0418f751d5608b4777807501130a2c7994075806221fc414913480a73fe40418f750f3e014c00382cb1a36297c343800501562714a4d81b314ee2a3c2e9822d1dde0144755803117d63fc4301843f1f8206344f440539d5608b477780311e66122c15b93f9107a1ffc028807509be01ba003c0071eea020c70b80071eea014c6dc81071d5600c40278179000a02240c1806f0ff220ac05d83cb01ab437c7f840899c2e001c7ba80531b72041c002808881770e940f1900121b63fc2029c0071eea014c041c6b11ff1014e00386870106001c0bc8f751c2e3aac34380051dde014c4d98837105602ec066c1e31fe2436c2f240bb879634a47f840079c2e001c6dc80cd05163ccc15c8845219e08ac05d40cf846e4002066c687000e36e406682370db103360038db91c2e3aac0028237200208ac2fb8eef16be10d415d8ff0800f01ac70b80731b72041470b804f000a033407080cf01aa0c6c14f82c9058e3f9c0038eee81ab001406a40cf9c2e3ccc15e809d1d5600c402781a500aa033c7778807045a42eca989000834b001424b852481c300141458f331092035624b849909de3fe2066c005190e022624583b280e7028c1e38a0e80ab014c1618a0a800b01540938db9019a08cc8008073000a00bc72e833d066e3f048058fa3044a122c39a87ed1ddd01ce08180e11c2e01540938db9009e04ac7fc80cd0466400422380730fee43641128fc11dde022430e81cb069a42bc7f38fa31e660e2c1c740cd80aa3f040938db91d5600c40958ff901c2385c02784090ff220ac3fb90d92a620d4480085c3045a3bbc9f890af20120ef479940bba7e23bba003d3f1038a20f44058006810708bc2f2405581063aac02a85e520123dd43588ff921b63fc430181291b72038470b804f02063aac0188fc1031a285a041c0831dde038470b80531eea015480493f1107a1ffc35885e51ff2040c11a8fc11b72436c7f8803327dd020e11485e500ab015477780830452400404180551dde089c04180551dde02ec0708e171e6602747ba82a5020636e402780d505d23f9c0e280cd1012))))) (q (q (q (ReplayFast.packedGroup 6 0x396051801b0b4e1ef43b087992196183450e81a701ca043c32986971351043e20f87b3195e1fca072c0a3143a1ef400d85a70ec21e64865860d135a30140fa8c2d01ca310c1d6802718fa1c5463489df18e21a3ca828977167e306c61b81690602032498288b5117621ac42a92c081cb3a1c1ec844d2955033e051802709521f14051801b0ec21ef4067915f18ed033e05190cb0ec2169c3cc86df0cce317c63480dd1245009eaec801b8146006c25c80cf0ac21f4c27a87bd004e039426a873c804f028c3e9871b0f7a1d4200dc0a303961ef43e980cf1c4e13d428c86150e3a006c10791f3021e18ec49381b28037028c3e981cb004e071c30a801b0e39072e05187bd0fa6033c38d84f5235e1d543038209039618f44da42098146009c3de87d30e364dc410683d9019e389c17b80c50412082a0d9c0a30f7a1f4c0678e270ac208bc81386a12051043e08786b30d4240da087d03b0d4e40d2072c7030dee20d48f98587095d033e05187d30aca1584298856901ba156c1f6810f0f7a4a6c067822b214606cc11790270cde1a845a18c63103a10940728c74845f028c51691eb137906ce05187d30366538a115c0a3019e1f4c2ad8565253615844ef856901ba043ca188c8d0a521de481381b38366083a067c0a30fa6156c2b2929b0ac2277c2b480dd021e08341ec80cf286214a43bc9026821f028c3e9871b0f7a043a067c0a30fa6159427587bd0e364dc434b869329c613d44f88803106a55cc05187bd019d06ce05187d30aca13ac34d84f50d261a5c40194e30ab615a4298820d0f5e1ef4ab083e3247e1d3c39088350c0a028c4ef81b318fe28b43bb8779206106ce05181b30f86214a107c0a30fa608343de91f3041e14b45d3811f19a1083e05187d30f7a47cc2c5857d1c4e02cc010812b05f20da40de833d02f1082e105802101461ef43e9871b26e2389c27a82f90e061bdc41a8bd309d5082e05187bd0fa61c6c9b882f71c4e13d401088ed235e1d5487e82ff0dee191c7c488350989082605189df0ef21f0c5c980c50eee1f4c27a8209207a1c0c37b883518e2032c08e8e24841304ac06241df8d92230a0e5c0a30f7a1f4c3e189df041a1a1c38d84f5188614641cf83ed03960f8401081df0d261a5c401875083bf028c3e18c050e3a0c043de87d31c4e277c3bc871b0ac213bc6388f890eea317c27c89e48397028c4ef87c318860e7c0138468818b028c646402781461f4c38d856109ea277c3de85691c4e077c10487790f86561401381570e3a2e8c39291af0dee39dc41a80c50395082605187d30d8a028c3e981bf0baa15d20fbc0a32811077e05187d30f7a055c8fb91f2839715a438d81570e4a46bc37b883513da13bc71241c988f2127a0e3c0a3286106ce3e1818b81462d0a067c2f90041033605d818b0265016e02d80cd019e3aba066c0cd2575016e02d80cd1f3506be2938d0e834b37b41418e248333066400240a381460c5a0cccc0d200d028e1e383c10145041e535845681ab22e448389a513e1033e13f800481470c341da80cf273a0c4c0cc80a313be0694118914e814706641da80cf020e028c0d7823101a906be1da80a3273a0c4c0358067229e069618c82be83330f3418b40d58626019c6c6827b1bc1033e08383b501464e74067831316b616c44ef812b062e03541da80cf020e0c4c0518b5b0b6204ac0ab87df0ace13ca083c1070769043608680051c8609d472641859e3e09d47b2413382661e4c6cd413384f60a046bd410d8fae1cc2067c3b5019e041e1c78316819f033c18983b501464e740868133020e1bdc0c28ad929221cfa0c2c313076a028c9ce813316b6277c2e28317099206342c7812701a9041e5ad89df0b8a45141a391ab099206e40c6858f024e041c0e682be82670c4c067939d021a0ed4051823100ce453c2648ac5067a0cdc9ca410d994228d43388004819f0e6c06740e189a6110a067c10d0aa2028c865810d0aa2028c189872b01c22d6c3df89df14ae25e42e28ca50e66218418c80ce821b0c4c57e83b50e560c4c051823300ce04cc85a810d06720614359951521960fba0c2cfd504f63c8a099c231229e0c4c0518067046606140998254830b0c4c051806704661cdc39a81850a8e09ec7b041858462453c051806702670cf409990f921dd04ce1898ac5099104362ff90b4817702ec13d82731ecd038657e831281ab0f3415f40cf86260afc56c8503175d033614084ac81773c1c1408f248157381c13d8df681133fdc7a382771d71020e0418f4504ee3ada041c28304f639ea03bc7610f92146c162407387560e546054071958e01048b840538252026a01ac4bb08f2108427b8597080216aa014cc991dbd001e2d085d0800b00d42d085d1000e00d40148005078e2af2003c07100a600d40148007201200143d5900d078e1efc55d407180e600140148035190e0ecc2d085d1078e3f9c0298abb15322af43df80710dbe1dfc49888d720ce2a8c8478a7b076207e45554073800a00a401a8c87076616842e883c700a62aec55e87bf00e21b7c3bf893111ae419c55183cf000a00a401a83c70b4217442a54071806a00a400283bf2015014e6bb8035941e01c45078029000e40240028d1b12aa1eac3d18fe7006a483453d81c51c2e014c2d3879d028629ec54c80fd076212ac41c8aaa80a7) (q (ReplayFast.packedGroup 6 0x68c255866f095a01e426485190f02006c9ec88dd11520ae421a84ff8ae20c7221ac50509210ae629081a30b920ae2217c50113750ae628c87810a42068c256958507661c6c00d859527b20ae446e908b0a161b7c89885e487bb069c0de857d07b20a745b48acb16e105860d385a50ab606f40508160834735dc0d1432daa220372110c42701b905d61ee8175044215a4393832c883f06b43c243e983b20eca124d5b901b9068e0d18cac8417157c06e41df8182168427d8557271a1e943d4905b02c1068e0a18c87076613242ff849f034603040d383df028213141b79315189d068e0a185ff0b5e0fa20a1c143190e0ecc4b284a902ce077c33080070c1a1d843e483ab0b4216bc264841f06e612ac1f486c1041612ec0d184350e2220d412484ff0df21b5c4428e010bca3fbc7a183811f55082e33080070c1a1b7c90b84c5296e3c9c48c8835116255fc21a41df83be050e33081430589077e33080070c1a199c36f89650f920eac64383b30992107c34384a906e6059c10584bb034610d4388883501ba1be425586370f0213440ef89ea8347068c92384aa84171984003860d0992321c1d99217098a0dbc47e820a883f1d843d9841f0ada1dc43f9420b800e1f244d586770cf219840d680b7085e0a64105869719f219ec24188388c4f12f4aab41d3800e198430687c92a42074c8a846238e361a4c34b8803139d185609381788793040c1e4452986f22f12051c0a30a5105c605181708bff028c5de43c981460f220bec0a302f901ce051807286ab028c1aa45f9814618ba071c0a301c51576051855c8bef028c83844cf8146133a2aac0a30aa90d9e051836687f7028c1fd4475814611d21d1c0a3074500460518010824b028c0924079814601e22fac0a3177517960518bb48bab028ca1745d181462e7a2e6c0a31489147e051851e8b93028c459441b8146106a16ac0a305a9130605184c087d3028c1f441c38146070a2e3c0a31835170e05191108b6f028c89345b18146408a188c0a3062116ae05190fc8aeb028c3a045738146302a2b6c0a313c1158605188948aa3028c4a04215814608522a5c0a315f1113e051844e8a8f028c9e845418146289a293c0a312a5148605189548a37028c4d345118146288a281c0a314390c6e051831a89f3028c4c144f5814630ba26dc0a31719135e0518c6a89a7028c61344cd814631a2265c0a3142113260518aba898b028c55144bb81462aaa256c0a3157112ae0518ab28953028c53d449f81462af2247c0a318e5122e0518c6e88cb028c600445781462cea226c0a3187d110e0518b8e886b028c55a4425814630a2210c0a318e110760518c408817028c59e4409814630aa1f9c0a318ed0fc60518c7887df028c3ed43ed814631d21f5c0a318fd0f8e0518c7a87b7028c64043d1814631b21e6c0a316710f1e0518b408783028c59f43bf81462c721dcc0a318890ede0518c1c876b028c61e43b181462ca21d7c0a318850eb605189fc874b028c2b6439b814630221cac0a317fd0e460518c02871b028c602438981462fd21b9c0a315310db60518b0c86d3028c603433b81462e52191c0a317250c860518b808633028c5c8431781462e12189c0a316f10c360518b9685f3028c57342f781460f8a175c0a318f90ba60518c4685c7028c61642d998660fac4f342bf97d206f215ec5a5075d0aee051881c8127024c06e42b98a8648c215ac96f117a1a7c77e422b84560abe23780dc855b17640f58520812f025c06e42a99df252aa139d2a901b9097e05187bf18d509660ff824284931d844ec421f816e323a078c0f1004225940e041699b2e453c04580810f29043e3b381ad0b4e28a40de40dd81460aa4139810f18c203745c581db1562006c12440dd81460aa413980dd1562077459b928902b2497c0618bfd238e087c18088e7101e578c8a740dd81460aa462c80dd01464614506816912ee318a0b4c0a318b228344ed8c5d021e31846128715055209cc3e086e9244633940a0818925222cda087c0a3055209cc50681691716043c6318259166e07744bb8ab0821f028c0b48b8b034e0aa41398a0d04be06f412c8b3703ba043c55842598552096212fc0a302d22e2c154827304be0774ac28b3684bf028c62c82a9003609cc2d288c9270623744608a0d1562097c26b8c3a82d3028c1548273037e076c0b485d515610aa66bb80a3190e2cdc62c82a9171631842d781d715621d2444f8c62855335dc15442ab873e0012154c0a30552248462e8c61018205046438b37230a30941b7931518a50aa60518c610f7e314a12cc2730baa028c55881db2b0a2e2a10fc0a3003609cc62e821f27b103be1ea874307aa06b412c832f017e02dc07742a5a5124e1c99f80eb029909ce0518c5e83d302fc0f44255853a097a129c7c920d108be7b88d93087e3dba115c6cd275e111c1f58114841f06b4aee420d942605e2105cad30e7508260d389b683eb1e545cc41cb85be05e20d9c0a3099505a605185f918bd043e84480e581662fa205acedd0ad202d2067c0a3031a2cfc05184d51671009e187819e8037006c01387c5014612a200dc0a3143a006c2d380cf0f7a1d8486587990c1a0394087865311fa1fcc8b084690ace463437d9173028600844f68bb2821f028c00d85a70f7a1d843cc90cb0c1a28743d9826f0fe5) (ReplayFast.packedGroup 6 0x3c24028861d0c9a442c70187ab00523db482b8837107a1fd43ff940b11ca000c1c28f63066e393461c8433274d0f1612083bf047a0a6c00280110d6e04446db43bf847a0ece008859d157d0906095824081cb03947bb86b720050e9e56e8d9287473cc42228f2c8733044c008436b86d60e321b8c835096d0dae1b681d906250d9630e934a86bb0fbc1a7c76121e90d0e1a186bd0d050d0e7b886a51ff50ae62228ea482ff0ae472d4117822e05fa162c31f04fe0afe21f8ea485733fbc282900485030f34337818a84d7132c3378540840316bc23a41f58d0a4a020e2c1051c3107066db81051c2906ae01080692aa105fe7798f70822f045c0888db48027183c0108c3500265542090cf711ee610f47b740d9806e153c026c043014a06f443e80cd0b4a22442d085a7009a1b7c19c8195262e11d40e3840b05f20f042e883c701b2356406e40d98c8e26549a7842b03e901360de85a10b4a169c1a180050086029443e80cd1122065498b8475038e0e8420582f907820e2c197832923f217441df83c7009a24e4051404da03207141a78e2116fe3bd201bc0430a9e069c0118795229e036401b90db12ce0ae40624037837206ac0d6826b0086453c011854f0f2a085c2f1804d053e2e240d481a70b1615fc090817f006e08040e08e4c840305fc01781c11dbe3ddc9f68837102653cc0a58f63067253b20e0c3b1073e062c93c879b0e021ef426082c5018900de6ca8d9d1ae6356c6c893ed006e20dc41d881310e653cc1b896091b1d05fe0bf8d5b031236420bfc18d0789048606c914f034e048406e864702fe4c5c1408bb682ff0c0c00884c10e26006a090c1ab035a09ac2e980d90086008c2a787950bb616240d48b89036e162c2c2857f101a10cc4b384eb1aee192206cc0430046153c06c879481cb1a9446840df9b763fcc222900280e706b40d3854f02f208048a7879500e654ac06f80d9842e0902039c54f0f2a01340dc810d02f206a40d58229158a03641a4870501ca040c28483a300e600140978cf502fe3da4a32853903821a548e1812081cb16142c5857f101903662c2858b0a9e1e540d681a9034e15fc06f880d02f208a42a780d9138633d417987ab122a006c20240df85ee15cc50c407383d602cc05c807301b2037c0d482bf00e6039417081eb01be228444880b90236047c06680b30042169c2d0801b06ba101449483ee86bb006c3f8835d2ad2154440c435d8fe206c4a5440e583d601cc06f88a1112202e406c81a90236047c06680b300420394298853b0a7a1c1409a813b23ca11b40de91970b4e23dc50c87f106ba52a2072c1eb00e6037c45080b901b206a408d811f019a02cc01080e503ea06f42d385a1074d03960f5807301be0392039c11b023e033405980210202017c030836b073206e41b2943315fa01ca1b2ca8700e7286419b836500e50e668fb839911f245c4a6a91b7074f0ce4448819508ea071c33a931708ae102c1e084bd1cd10e6657e8a192be615ca08ac46f022a03721b5c021019a02cc080805f00c20dac00e811b023e07ac1cc876d07a653541d389c511d62cbc13485e3294a09041d981bb141209340f38181036234c21d9c343245e1d1c31943a7835a0e7419b91b7158a06540c583c1079a189c22b43998042033402f806106d6018c2b08afd05ee30c429f81c100421a541a48061009a046c081914f07320cdc1ac810d158a22441d180050243232c09043a3826602ec017848086e72524037436b8b4e03c42b082f728fa1e9487a81c186720daa078ccb7067a45c2066c1a7017200845eb8b6915fa03340f580f121aa0e8c1d981c1074e0dcc3188127025604745b285310a760744a7487ab096a1fc21d9c3a3019a179c0f585d917ae069c01085a707660fa6564854e87671d84318812b023a14dc29d81d11c1a12d447e87ab0bd903364bb80cc87471ef436e801a819b00640108bd716d22bf484488a115c602cc05c89b9023a0e8c5f48c35158a2dd434a819511220334465840a874730d40bc40cda11202cc5f480b913720474571802117ae2da457e8195186a043406683a183160e7c1d8437383d607bc1d38b5a85731a1444840a982f2323c05441a383ae0c5a054c7890b1901e60bc8bc30aed004600883b302ae01e42d381bd0b0a1d840458169101a07c4054416d80560804a6e41438b4e05a2008c01102da01e429081428023060c0b680110991050e0a181d282db576403c4125834e05840e64085810a037207bd05918b501e60d184a9093e01e407b84c91aee172207bc4ab0e9216bc2e440798956068c254849f01ee13243a484c90b5e01e207bcd77095a068c25483e9024a03dc85284c4824b03dc2628d7702ae0e8a07bcd77095a068c25480f702ae0fa207bcd77093e0d242568125034612a429080f703b20e7c1d99579029e05cc0f440f79aee127c1a4801b095a14643c093d911ba22a4255866f024a12ec15c83a1110210d43768491093e12ac256878106e6006c9ec88dd1152237c2a184f70cde166c0d184a90b5a149c29080f70bca101c249847b08fa05b4062813125ce07a221ac66f09fd0dce3ad86e506390ae66bb849f003612b428c878127b2238448484ab0cde068c25485210d020ae41b9831b05fe3e2436784f30c6a263c93083e885730d5c45341a38a42068c2e4849f0a42))) (q (ReplayFast.packedGroup 6 0xe600680d70012013c11680551b66359c6dd8d750072180c18d82cb02250156004804f0022003418d82cb038a0c6c165801100aa04146f54055845a0c6c14f82cb01aa0014008805527f22f2c41b4055820a37c2027c00902560034187942d000a013c6dd86a31b69013e006800902560c3ca16800501ae013c02a86a31fd901560198005023a04ac081822d0d463bac709805105860702027c009023a04ac06b8ff31ff63864027830f285a3f0c2a98004801b084406a80d7001a3fcc108808d0012045406f812b01ba01bc072860d072e08a4807400d8422023406b800901ce36cc6bf86030c9e015408a8db70d0204ac20d861b002a2b34037829f0c1a36f40bf8215059e0b446d38db10dfe352419a809d1b462d241a5800c82ff039c0468055047d044e9ff8d4880ab035c6d980390c0635fc0048055045a369c6ba93ff06a2352441482d521b222246d840558012040c095811d1b6a352424c809d045a01546ba40e78422035c0bf8115011a00240c7860304e2004418d822d053e044c01880e71dd509c606b81150c0a03fa0e0ceeb1f7a4fb40c68a14831f18147f680ff073105fe10880d7001204ac008806f0c1a05fc0c78e5700822d8c0828e10831f05041a3417f811a084406a806f0c1a17c434083d30062063c0a095af02fe08a4802861b2a6220cc44686390d4e1cac47a901282ff0024037868107a656bc306812b0022035406b843300da1114279817f190e102a0c7c0090256004406a818f01ba111472d804116c607020c7c00901aa035c09580e51cb601bc2f8841b053e00c41388de705a2063c71e4271801204ac117c1050021039600a8b5f15920354020802b16c6029c70f855f240a11c429980e4845323fc3004211811a0024002858f098609e41088f39045204ac00883c303420a7c01880050bfa0b4407385b88453001413c86a31e5d08463508004811b00246b38ead011a08a45b2812b0022068404682110012359c1148b65045a16e420d829f0b8a04ac16a8287192d08a6351800484230234002869f0bbd023606b8ea51ace002406a81151d521a04095844500222b2406e934f020a04ac5af8deb05aa2d8c020808d14b64fac27180c481cf508c9fc40d7808a039c5708b5f0f2a035c02280e716c62b1c00889c70b1e06860828aee830b1d843ce414b861e09a2073c045138e039c0a590e30c260d3a0a5c9c7051d039e2d281a101ce0e14389810f8a320fba073c0090256525c4e38685080e019a004c009138e002407380ff0c0a043c2958533077e051e23880dc821f002407380ff0c2218140878067022a30d43c48ac91096047c1e980b30172051c06e84e5269e4db42518cf102620f14504930f07ca2ab41aa41478012039c07f86050c220e9c09882d907464ebc13882b8826303fc3028611159230d4a16809f0291043e00480e701fe18343308c3481ff06ac61a40e780220ecc0878f6f001203547b98e891b261a0413795510c1a3de4073887d0082216472640e78022028455f40d58c0a01beaa8801984de1a02004c00900320eca004c01900222f840888019178605e403780e71c9a2f84744803100220354417881501fe3d8ca79806d001103fe00886d1157e200484788e881cf029400881bb157e0b740cf40099d1200c472680d5105e20540028e890bfa00c407f848913f600240a340d5800a2474744406f803205e41e5806f01ba0e9c5f08edf014a152400880dd00da39340288e89006205e4002898b105220bc86c8815029653cc0a394ed1ec604c430386d713ba3ddc31093f904220a7c160834911d63fa2037cbe11dbe01440028e89006200640bc80a5086621f40208e4d131620c43ff93a68033006407380d500960454037912b00cd00660738005030a02cc2a78aa10e260d0c39486250c8e19141ae87b507de08a432e8903003203c2114c6250a9e1a4c4c341858e26019a06ac0dd17c20c7c06a84472c16175a078c67308e9039e2a7884b229e00142d58673000e11d206acbe1000a0b14117406f845209fc15f811f02060014336867301aa3dbc7018edf1eca00cc027818d00de1fdc3fc87fd21b2224c43993f1081a3ddc073872b0e8e0dd4a76834d066e3d8a06ac60b000a1a9406a81851f86029407389dd17121d1c3a2876e81ab0afc0c680050d4a09d411482bf020603547968f351dae00cc073805100de1cac24340d585fe001435286730ce208a413f82bf023e1ef408180f101aa0e52078c0a514262e242208ef11fe61cac028803306e60dda06ac0a50c16010c2a7826309fa035407885b6857f00142a78d9317c209d43058d7f014a1a9423d8dba84ff0374002822f04fe1af46da427f800a0374117827f086a0afc18f443581ba00141178275086a02942a7860b068611ee0738a9d0cbe03545c444359e5a10fc79744078a320d721e9c59f0f22019a1e2c5a70e310efe6548d11088a345a1c2d16700cd0a562cc879c821f040c0888ca9052a1a04137810f2aa2414430882d8852b00145f0827500862b1c6bf426792660372120c29f083500a601481c08007000c1208295008e010c07280050ce221f41338761052a010c02380e5051f16ac0024267949a20342d085a7032a0aea072c68104ce1e2440640298d3e36ec77894bd1fe5000e12083bf047a0a3c14d800501ca0f146c98f731dbe) (q (ReplayFast.packedGroup 6 0x195c137858d0b420fbc5a782e700f208ea018c5e702f200641fa800b01761954a0881e90a02195c13780210b1a168400d8a09002202fc05b89b91c3e349c01883ef2b320312018ce2b02163e3a005c17904de174c05181b90376034c01880d90bce05e400c8021002202fc05b865707ea06dc5bf830909de002a018c0d902f2195c32a80a30376179c2f18019004206e450d85a900624ea400880bf016e09bc1fa824d0b7a28244f785330a020004a1e81b716fe13b423888d91aee01d465a8ca719520e042e140758222334c66380751a05036605185e702f2006432a865707ea0bcc5048501042e07a2051c019004200440bc865707ea028c2d080d91c3e349c09e810d9f6a044470240d982f2006405180bf0ba602dc137810d01b202d494e85cd28a504362f380190b4215fc0108011017e02dc4bf80f5039e0c2427782e70015036605185a1003211a2069c5011b9d028e00c8021017e02dc2f385e302f209bc018865707ea06f40d481a7041e1e5406980a307de02d406240d38bc605e413785d301a6018c6bb809f068a574c387855f03ea436ca2740d387ea085c17940bb807650443ca4019803205e2051c01b017e00840f481b7282213bc1848dd900360044277830902223e3a04ac1790caa195c2ed85d305fa1632018c5e30bb6174c2f38640801705e432a865707ea04f40888cfd1f163c3c7478ee3141200c41c9887f0a2e393c005881080f31d1c5c3404f800e43042b185750f1e2e6a00ecbc302f2029400e804f00f202542d380a301a6069c8a780c4814705e40528bc3012a169c0cf91010a9e098c6718986812b025403c914e812b01e45f08003009e00740088bc302f2029404a8af715120aec0888a09073e0f9c0c383b0812b007402780c502f2025454e844a812b05e400e804f018a0f541c14079803a026c0bc404f803a2d7c0bc80a50a9e2fa406085a1190e16bc00e8011037a4c743ca803b00062f8408883e7030e0e8488083f90e021ef40e1404d865e0cfa00ecbc302f20294a5280cd009a01f403c801d0b42013a03cc04d178605e405285a7009f12540cf401d821a0072026c0cd294a02e40bc80a50a9e25ac3ca8be9029206f419f85a1065e013c0e28004803b0074121801d018a008405981790a9e0d0419f82390c0e06ec0dc8be9042e18ac2e08078803b03142a7804d029201f4062801d2382224423a8021000604cc089833d0f2e02ec3de818d07820364205401d8a9e052400e8021016605fc19e898d006e43ba026c0c5004206c400281c50a9e53540c4818f263a465c2bd8891035a11d4059804d098e04a44c68095027e028c29d902709621fc2026c0c5009a00820c7c0c5016600840a881af031d06260e28c3118aa1baa086c19902f206c419c8337000a1a5405d8359021a22440c4840b120214140f24199833206c400281c5071606820ccc1f1038e006c3388005038a0e2c19881e700b60cdc0cc804c83cf071c3388005038a0fbc38d851f1fc20b7c58141a1836200140e280c52b8e147a0ccc0c5035a4354448847503d606640de81290af615f46a5896b00fe4d3405184cf204d06660628151016606ba0c7c0c5067a05fc0d88005038a06b40b18337028206640c791970341066606281b1038e22441e082f90ba20e9449c840b0782001423a80dd01464a543bb9030831f06c400281c5038e058c4488337067a11d40c7819907de0f5c1b582ff0f06144c49680a31b9a06347e641c5838e0e7c1d081c1862e07641d741af83d6263406241a1818a05fc0d881af0b6506666f0818d1fbd063e00287bd0eee2a9c0c68fdc82ff169c4c2829481b30cf40a084c1252a24e406e404d818a03c400d803721aa2244122847503e643bc06c81c7014601347cd8e51050a366c1f78187109e2f8c1b383c10816238c2a193c2809b000c01b90ef038e0e7c078801b03d60bfc0268e6d07de0dac98b89cd0761047629981e72959044e03990ee81b303647324107835a0e72072d4a704f60392073c46f01ba34540728283064d03964cf902681bf037c223843d1ad20a0c6e640df81ae0a0c3518ec081af376c21f902c813b111c21e8dcd04f6360a046c46f01ba353c223843d1a99015610182ae809f06c40104039932a0372014c2db13a100367c084451f0d00268c782f6800700e40148009001a035c1198115044a000c0274039801a00ce308806e80530034014861111f900a600480d7001a08cc08a812b06360b5c14f8429077a08940028583005236cc6bf8d751b6e193404e93e9106e1fd4449825716920ce419b8dbd1aba19cc87240298012003406b8233022a04ac112842906360a7c1de8005045e160a006c0d70012003401482d3045a106c08a4029801200341de8029007200cc5b2812b00a900ce004800d077a00a401c858f01ae001469080330b72014421f845b0bf50156004800d077a00e42c780110a96068201cc60511f900a6004800d01ae0454095831b00521a0447e860d0d361984277402981ae04540048241001a0ef4002858f0bbe16e4a5e8d20801b035c004800d00720454095805500520b2c18d40558012035c01c811502560034163828d15fa176c5638b5f0082088c194833e8053002406b8039022a04ac006824106360b24014905121021a02014c0050012035c08a812b00520042027c1070331) (ReplayFast.packedGroup 6 0x3602580130b4e006c00686e1160a016c3b387990c1a01ba006c04b004e004c00a804f00de18143078069285a0034277926d0a5e2432034c06f0c1e181411584f324da159ca5580c4809f00540258013178605e402786631071013e025801302f202945e180150b4e41dc3b38027015e013c41c8afb001a2f04068926c809f2f0c0bc80af19c60f5c18292ea802b012c00980150eca1e2410640158096004c00e80d50096009c00985a70f1a41445218387101a00545668045045613cc9368567018a069c56b9251178d012e00180270022004c933859d006604cc0888105015500f6a53843d088e360a01bcf471e8610fc6c3400d88de0374001800d009600dc21f8d9904fa35b201bcbdf1f05003623780dd000600dc01e844717aa003201ecbdd000500de21e84450279009e0138013006e05e42d3803d067a061201ec027002600dc0bc80430a9e169c0de879500fa01ca01bc013004e169c01e81bd009e00dc00e404f807a169c0de80270026153c4a6403d8b4e009c05285990f3a004c19e801c804f004c01e8131004d00f65648985004e15bc01e8b0680973ae413e8f86807b04a48b8898502d5009e13795510c1a183c3028ac9004e004c9d792b7007a04a436686c30096037403f814880971b349d7843d02423774746403d80ee009c009826f2aa2183c302822b275e290c4c280cd0b4e453c01e81b90152139406e86370f8e0e9201ec7bd002603341f287c70981009e1378bac802701c400980a5004e0c3c132402780e204ac2d38013014a1664025879d004e00f406683f90106000c1de81ef22e20ccc07387470c0e01a45508713146e03c4698804e80e3004c0258083000600f4008926700e20c6c165813d020a0692038c013014a012c1fc80711512001c0d0407180e2004a025c01301060294828804b0256044a041c1270135012e0099051014a166458382c911f20b1c32c93db077a07bc2d3804b002602940899050809706b405c8c1122e204e46628e0c802700f4045808d024e012c13781fd0356004c308808880970234093808b007a2d94041804b01390236046808b24590226001808908de0374a538277064d012e0d780dd0096035a06dd039088a40aa06bc0e50005023606b8ae116be036c5b1887d0f2a029c00d8011011600f407f80df16ca020c04e81f3046206bc6b5804b020a023207fc0110c3238ac0f98231020a35aa06fc26f011600f42d3878900de18441d491a11c19036e5af8011011600f42d38043008a010401d8b65037a09bc0fe8c9b063602247da808c81af006c045803d0b4e005457080d701b618645b2878d0f120c6c06f85cb190a031206fc1a72c2217ca06dcae1002a010c2ce8cc481af169c5708169018a2f4418d408b8256106c06b804110fa029c0ab808b09de17a45e880c4811732ac04540d7811601bc3068611068d033e477861711221c2cb03408b800e04ac067841b0a4a28c42d387610322203404580c4819f106c09581eb0462010c003914f0bed02767a3903504f63fda041c23316c9011e29b8422807b00f406e804709be0042023c03d0972020c56480470cb2261454a859904d20c2c16382c922e223e409c896b030204648f24047808e020c01e80dd013a181430781270006033c06b843f1d6a09dc7a140d787fa000a067cc0f0005027607f8082808f0c3c04186112aa2195c5648b01102e23f401e82330462011c02580dd0972033441c855d03c215b43e489030086036a041c03d01ba033c041804b0139020e06e86150006163c21f84470bbe582c041409d846608c4001809d0512035c21f827b1e85033e06785a7130a009e0238026819f00f406e85a7024e02941de80030b321e74a4b80df00d3169c2cc879b0e8e11040a5403d897200f40088127019e01a408440cf807a0044389801b016612e409381af039e02e4a9a81b129ce06dc1ae878703c6163ca5280cf0b89078e0938a370166169c0f783bd02921eec21582c90ad611b20e7c3f916b506de3808b6b238610ac62d82a2836354d42d3846f0ec22cb20d7c23308de54d44484109aaa207f4750403d82060c6c08184b90b4e00f492d8308807b040c25c81b7097206c408181af084e169c0848b63007a152c16a803b16d628dc5ab8574836f2b24213801500de1814307846f011e0a44a2a887c821328c408184b909622bbc2c38109101a00ec2c741b185960b3483e41af884e06bc118823307ee14c448941af846208cc23741a1878613bc16582cd2a99067e27180dc83330974005418f88421a3c1c6418d831a04440828e08831b35540858d9e831304440828e0a82ff15a449b9593103104fe0ee8456822715248b840f583ba0f1a06cc02103b60042069c56701b902ee1dc839f07b5028e0ee84f880f3077403ac021002100c61f5839f075d006640189a506a5002e01885e702f200641fa800b01761954a0881e90a02195c13780210b1a16844f78a09017e02dc03a82e7090a0314acc824e80eb01d401885e702f200641fa800b01761954a0881e90a02195c010858d0b42174c50480b700f24f9406284af24ee13ca03cc0750062179c0bc801907ea002c05d8655282207a42808657004216342d0801b017e174c4b080f5061213bc7a7904120563af477b8ba903c501d601885e707ea002c05d81790caa0064a0881e90a02)))) (q (q (ReplayFast.packedGroup 6 0xac10480e1192205bc09d843b0689038603081ef04b6074406881ff060e035404f825d047a00a404880750c1e0b6c10482df01c2184c04687a121ea2afc0c68819021500a60f7802880c308e403041d3a87a05e2030c30700c2304c17981ff02f250f4307819903a20354068808d016e027c10c81650bde1bf4862406183fe05e4a1e860f03a6074406a80d1011a0184173823c80c302840bc819900360bc452c806102ca43148cc8f7f20421aac81241d383fe074404683ab03a608e4183819902f20bd41788a59016e183ca1e806102ca43148cc806683a7074c11cc23900e9074e0e983ab00360c1c0ff81d101aa02340cc817905ea0bc452c80b70c1e50f4022806112c2059488491991e2e3d7c3558f5684731a6c0d041d180ea07440d5412182421a5c037422d808a22620f8c04501cd074602280e71132184ca64418980ae03ea0afc18915e9042e0e3815f021604443bd8d5282bf114c3bd8036825b025c025861f045a137207bcc55012501561ec8092807b475426e4017802e0aba01bc18b03ae0c3200bc03d006d004e11d801720c214dc29881a712ea024c0098915025a32b40e884a50bb2179c50480550f1219ea02accad03e2024c78d800704d5004e00d8239002e41840bd853d0a7614dc298920d034e03340b1815f128a06ec0e881f10bb207ac120854f1e3609ac28e8013046e0d0407b8787297615d2009c013028e06ac02a401382060d040098701094e15d2120c9450bce176433d8945003608e43c68c5a847308e44a24017848241840bd81a7019a25140e88017060e2efa120d0610a6e069c4a281bb0bce0094241960d083108ee830817b1792509208ac261012501561578055022a0df41bd803d1e3104f60d981a1027908e60f881ef0e86024c527823906fa0dec78e423983e207bc3a1809319b6293a119cfdf1fb21a7c7f1423182ca04ca117c42f005508b6199819481e70c1c0ff819916661bdc4e588b901e508ae1e7809284531bcc049415b9fa21df203dc17300f657c2043c14f0056056c0438194844b229c049419b812e066a111c4570d1e0db20b7c17302dd086e38d87e50ea6040c04142158356068404182211375084610d8cf282df05bc0f44203861a003c1e841fd8942024a0e9c3ab06fa38c404941c18112245c06e41a38b42082c2dd40df8442033c06f409381260702072c5a100b5005e01280170349024e6bb83b90346024c0e9831701ca08420e9d1850345024e04987bf05d1024e0e9841d0f7a006cac883170b421c9c04990c1076a1a1c2de85bf0416112422681d70309074e3de938d0035068e1dc81a3001a0ba43df80e5075e0ee41db81fd0429068e07283b707720ebc2d081d304162a341d78093077201d40d181fd81260dbc38a83ad12ca03040e282e902824bd420e41d381260edc1b7871503a601d41b081d70282030418b41d38c6e16841d687bd0f7e0ba44b281d30cc201bc17b86df076a1a6c34c844d04060cac20e40e5812607740fe401381ca004c06e4215862e084600783b48383024c1d781dd0381083604595d684071f24383812080531fcc01440938762024c64383ae8127024c1d841f39122320c8714093812616bc1fd815900365414ac2815703e6034c42041fd819a076418b41f5830a16ea0e0c093076203340e041e783020962049cc8700360ebc03a800d229e079c049812707d201c40f9c41d076a170c34641e79dba021c03d814f016600aa0b6c53b02de268c0b641e5812e57c20cbc0d30126065a0f1c033229d078611080e483bf088425a41cf8096020c11080dc839b0374a7380de838b077c65641b7834e365a0d8c2210961040e08195fe835f040c4fc41ab82062b6a0d2c10310f9068608184ee81f3040c07c40fb820603ea097c103063503f608180fc802304bc00840cf819e004203fc07f0021024e0498010830b139c008411f823e0042095c12b0021049e0938010825304a40084181862a004208dc11b002102e605c8010816702cc008407b80f60042043c08700210336066801082eb166c661411d8b0204720b5c29f048d00d62a2803482d30b242fc4137826e0f72011c0230aed052e76e8174829300341534139801a0712071c01b01c504ce2d285ea826315e446740bb801a02ea090c00d0b4500c6006803082331dac28a411383f613c2084c00d0b550416006868081ff003405b40f1801a19e2073c433082d037623980dc81cb11ac06e40df88da037206bc41101b9035622f80dc81a3118406e40cf89ca0372062c45901b902be22a80dc8157114406e408f811e037204ec63f01b9026e20780dc8123104c06e408d88ba037203fc07f01b9022e2ac80dc811310ac06e40838aca037203ec77712a101de76e898880e7179c2ee402983da00a2038d10700210086008800d004101be00689ab28f901a693b80dc80b703748538010809f274c0e6404b8c8e037201fc0dd09d20042019c0910021009e36f8660802b075c0e14013819e00fc00991dd10ba058c1a340138b4e004c01f953521c61c240c240138e5e54d4b01400d80260034013809a802700540098c31001a00ec01385a70ec2203200ac00d004e2b04019802715c2003401d8b5f0f2a169c0de887d00260e1c3c486e10036321c9028962801b00343e4804b0026169c00a879b02f202942cc40159956) (q (ReplayFast.packedGroup 6 0x260434381350c6a166c26a8ce711ba2304337875f2a1e1df436f86e90e6a08cc7b58fd3052e002c2c895d51f9d03e633784d50b36339c470890911ba23043b983ef03ce0c046e489810d0e03e43af877d0dbe083418840f981f214bc29e81fb02ae066a0f3c66f09aa166c67388e112121dcc1f781f7049a1a1c36386cb0c6a0bfc0f3424d8ee60fbc26a866f0b3601d408282ff207e414c4c0868f019e110a045c1630116570c81f424b83f601d2123c1db09b509160eb84da811706ac005808a817702ec0014241833e09ca01cc1ab007108fe89f801a808b002c02281a483ef01d40948105021240fa01cc1a10016088401c415b84420682035c06b00da073a045c08b28c9048e3af815a81bb3ffc0918c64810b069c42d8a088053020c042808903ee00a406e42358d0e32420cac0d3228500f60ab8347007a08d40ca423da7b202b418c423b8a1a2442101c5a502f902ee1cf8203017508e6007830c845f0864191421f8886003c247404d97d2013210cc01b099a003c175421790061d4a107c22f0ca10186046806101c108260eb832283f7076c0ee82f883f307740c541f78096024e044814680c3018404941ef883e024a0f6c467012505b61bc816c809b013404940198032024a083c107012507ae311809280130de400440bb86f202ea018c3790061077e1ee809283ab37f4049413986f204e2077c0ef012505ae1bc816a8227044c04941d386f2307a0e8c37903a9072e12a8092826f04dc04941b58b52024a0d9c37916cd06b658d809283330de457e418d853a024a0c3c6eb0125057e486809282a70de4892413d8552024a09dcd4b012504d674380928267338c049413186f21f7a091c379299d043e1bc93aa821b4b44049410ba956024a07cd371012503b61bc8aec81c34c7404940d7836a024a06ad4d50125034609180928133026404940bda89a024a057c1f9012502ae0fd8092813f0de41c7409d84c6024a048c76d012502360d68092810f0cc4049407b87ae024a033c32f012500961bc82f6803f007c01280fa80c307ac19b873a80a319c4155403783ee321c01b404980f6021a023ce81012500fea168b2f0d7500be183804700920bc4005802f05261aea017c1ff0332002c017804914b208b404e803e8093012492b805080930124028c00b005e49fa024c047001600bc05b804900ea08b49dc80af0d760a4c179941101f24c2c2c490d480931694005802f03fe06640248179045a022c8c98a488093002c01782e100ea08b40ef8685027a06cc0864047808a02dc0f6800b005e438c023821702c9011e005802f21c608b404581ed042e04ca01fc7f3176100be30786090d75002e0ff81d1011a034405580d50052067c017800b007e16d402380490a9e03b410f8045013e1e540f481bd026a420a024c307005d011e017830703fe00bc005804703a20354068823c808f0b4c0e5403f83a200a404689148017074401485a10c1e00bc0cf808d03fe50f41498299016e4e340058091233206e4862402f83a200a42d0802f011a2a32017c02900ce001c033802f03a200a40cf808d0b4216f406080130f560ccc02481a7016e035405581ff009e0ac48c2853709f603b48928093214649fc1458aeb0be20004028803f0d3e04c466b82b7073500fe6a28ccf17b63472017c06703a2023401485a10b7a02dc023803f033e16bc05581ff00c202a405e8d7724fe13ec017801509b502a607e80a880c303f46478061015300dc04d81d7211a0a041118e2e80cf074404680290b4216f405b8047007e067c2d781ff26da019caf0829903a602440dc90c50f1a069c01b809b0a32005204dc31309b62684221409189f602a43864067835a50f427d88390e19018624d80bd035a1e8c4f7927e80a300141c08d08805f16842de80b70bc238b45e087ab077a455c20f87a70f46024c29f858d0a46083c0178f1a809f1e943d48e0d0bce26ea014c1d1005201d406881ff01aa0684842823f01ae026c27d80ab011a013c2c481a903721e545bf960700ca14fc36a8370809f4354014c0472b7e01841a78075005249fc0e8808d09720ffc23a817d006e165c33784911156211c02785070a1e10dc0a08356809f00dc37483a50e36281a023c1d101a2453a017c66f006d00a603a81a124fe069c0e885d9012200a429b8501009d00a602393b103a2024430985d901a2069c030802901aa02ac04681ff005e014405b89bb0f6226da028c1ff03a2023406880ab01aa00a403080470c2602449d8802f0bb2069c66c8b24805f176403384a5094e274c0758177137600bc11f836306be004c90e402f8bb2174c743826d090a3a1c04982512096069c00d87ad037610e4017839b05ca0144781869f1df50146070904d1bc63b34028818721c1038634f82b71ead00be1dd8aa70ef600bc7658f0120a63d74028824b06c9011e0e880610156023493f85d90c2602441ae8047016e1c6c4dd40478bb214042c089d3008e1eac25b40618c1e49fc0b180610c1e49fcb03878d021d0186a1e829903a2035c27d80e10c1e01d406a80d1011a07fc2d28061094a08f45bf81a902a6373c4f7878b218903860d0807480c3006c0af402983fe0c1c0e880d500c200a406882dd047900a60ff830700c2096c12e81ef03a2035405580d1011a2c9c04f823d05be0b6c01486130122) (ReplayFast.packedGroup 6 0x24d449888af278204d42464001808e00842d785a100e20004004801f002a005c01a851b061a16c401d8025063213ec0f78163015a026c150926b028a532437e8e77005d0096023859b08f212fc2d086e9004a026c0918047012203440f787230a6e14d42998234806b011c00f8017004216bc2d08a8d001d007e010800100e2321c19d83db091e0f1c0eb80ad004a058c1f84009800201c40108c870012155c00b833b07b6123c1e383f103ae009200bc0470042082c2ab800100e2005c1868bf10631005e02380210b5e01c400080150416155c643800f0e9215541f1816708921a8401a4015808e0fb43a484428013011c00080210b5e005c10f8017002a007c010800902c602b2004c0470002008400b801f002a011400480fd00f60bb4150802f22b9011601085a109f62a3400a403b800201c419d87bf0619005602380210b5e00040388c870386007c069866f0b3600542218311097e11e4012809b024601ea00ac047003e00842d7800f091e0054012c047015a03940a082b4802b000401085af190e005200fc047000201c401085af04720f6a00bc7cd00410026010800100e216842dd85bd0f7a1e943d4905b001206f4046801f008a513c15680170076067200bc0210b5e01c400085a10b7616f43de81bd011a06a400f81af289e0ab400b814700e200842d780010b4206f404680bb02b9007e2d78075025202ea00bc089018a02ec0f44009804216842d780010b7a1e9482d87ab0f521ef42dd8071190e06e45048e0d0ba6176c2f385e32436002429f88f30426017493f8017017601d40d7809317d1005e9b680b1002d00269b680b10082008400087ab0f4a1ef40388c870e0a10ec0c980650012005e0da8107066e323c054812a80131ef42d7802501760c1c0044001804216840d380c10082004c00b89150f4a000485180850a6e14ec053804e800300840608013002e24543d587a907c207548c280cd003e0bbc05081c501f60d6c0a980c31a1632cc68e81110702340c04f8000818700840388017122a1ef4060801307c207548c28141190e088c061875f01921a3c212848f0fc6122a064c0470cde0da48e6839081870fb4347839a802f011c060801307c207548c28041019a13640d385a10a5614c42ab820b214606bc07382ef0142054489581d30f4a1eac70685d30bb6178c65793b3298e1b6400b83811f5e3ec434f8fac80e300340109157245a082c0d780748043011c03880cd0036002c071802100e3011c00d800b00e20fac2d3800d045e069c21082eb0a06068452d80ff037a0f8405f838d031e26e41808415132203240c485cf0cce18d4865835d06660aba038c0470342136400d800b0b2604f40a181dd00e2062c1ed928924be339c061839b11b622c49824071808e13640ee81a70b2600342d380ff037a02fc00983e100e20f1c1b68ce725060722038c04702b24a24061818901f608ec04480708287011c00d800b03f6076c071813f8a36050a09ec13d03b6110a09ec0470036002c1f69505027d03be0df80ee826b11dc12041138356056a07cc07d0ef903be00d800b01c5036e3378c8881af146418c40d5808e002c1ed40d3808e0fc422783188117067c0d14079801a01e202ac1dd0411011e02a804700420f4202ac04707a2034c4b2808b00aa0f32069c3c90117321c2668247008e54141e8407181a6073202dcedd02de42da023c4cb008e03bc26980db020a014402d83cd190e01c40ab80d7099a28e410e80b9016600ac024817309ae065c38a86e90ead016e06d810500a203bc269804701aa28e410e80f9099a168402d80ad1aee050426b825f0e2a18dc04588f081f3060c02380cd040102f604881b502d202f2077c0af01b603a6082805081b7011c03a40ad8b4201d40de810500a20232023c047190e0f341228d7709ae321c1e69185015a0dbc26940ad9aee097c26b84cb018207148c2814114724c54269408b8dbe1ba4a648a38808f1334056808b008d02b62668047099602b426685950036138426b8ce711ba422c2a68a390dd2141c1ff815711c2242446f877307de0cb4344863703563cf40ae80da81175614123405583ba1332023c1dd0799002e005877307de19bc11782eb019a13640238fdf207e06ac0ca91850b8d011e11780cd05d6140c3b983ef020a56b492b83f3064a1ba482181a1017e0acc02a95910536043a005c0470116002c2a68a4b073e0362045c4d5008e002c3b983ef03b607dc91580d5229e151a023c00b09aa1dcc1f781db03ee002c0df914f0749002e3b983ef001603e40b880e9011603342cd84d519ce2374460866f0efa1d644708909033606b409a813d008e044c055805502161a5c5298ef716ee0e22045c17101d2166c26a80f919ce238448488dd00161dcc1f7866f0dbe1ba4066819b01de022c1c840e982e2166c26a80f919ce2374460800b0ee619bc3af950f0efa1ba436f83ef019a316c102808b072207fc5c380e882e3166c26a80f919ce2374460866f0ee605c43af877d0dbe486418841718b36135407c8ce711c2242446e800b0ee60fbc0b8819b01320c4a0cdc66f020a21a4aa187351fbd05c626a80f900161dcc1f7866f03ee0c4c03a81051fbe08ac190836f229e0be2005c00b01f305c419d400b8cde13542cd8ce711c224243b983ef01f203341808dc9148e))) (q (ReplayFast.packedGroup 6 0x5e405281d0800f1c6c8d395488007001c00180011aee003c04c838d0a320fcc0c681ff016e00440258029009a07a2008c0470802011c268807503e20c040d58f80800f003c14c8047001e060426c8003000235dc04c838d05f6001c210800b07d619bc28c83f3031a024405f80b70516041c08c808700ce22e40158029080206ac0739026801f011c0058003000235dc1f5866f0a320fcc0c68105001e0e3417f800708420044097841b0166049c02483c1262e050464481ce8023011c00180011aee003c1c682ff000e1084082800b07d619bc28c83f3031a007468088911f0a10040418221009607ac3f086bb028e0ce402980f7030d003e02381050016000c0008d7707d619bc28c83f30e360634048815f017a01ec0da8133044a0434210801d0276045423192a30e06182c103868700561f840d286f500fe33d2003c0470016000c0008d7707d619bc00d89a1000e03341914007808e032c4d840038006041400b800702ae092a005d5d90001001e0018105000e0a4c08580098002016c0fd40078006041403a4003800e000c00481df00d207ea004c18d000e01040dd813702ae07ea003c0470002000c04180070b5e006c26a859300124f6446e88e11152242403a8109000a124424983ff08ee11e4005800f07da11940ba871b05fe01f2007c0cf01be046c0d8400b8002000c041800a8013011c06680010006020c00384d50b5e01d40598109002234c40c6871b0012049c02582af038204b4118817c8013011c00085af09aa1c6c04881091a62000ca548f8905fe003c24b815f00121694011400f83da003c2d2806902f9004605980b900ea0334000808d019e04a408f812b0832004400781bd016a080a008cc3118222f0c231811c801f02440dd808d03da383404a85d30bb60182001c00f0006011c2c985af0036453446e867f021201d2001c003001e02440c680010e36005400881d90066102a00ac08d000213ec2d2855b13de06f448b80a702c9004606680d70001003e02385930b5e006c8a688dd000e02340ed81dd002219fc0e581fb02aa0c62001c0470b2616bc00d914d11c2242446e88a9000e135400181db03560774007801119ba54bc6e940118b6208a4140400f808e0bec1818111022e374c6b5866f0cd642a2001c0470b5e001c26a8001019a063438d8003001e004403a80b90166005408482ff1a6205fc1b54015808e164c2d7801b229a238448488dd1152135400a4011808e16bc00380010e36000c007859300364534470890911ba22a426a801105f6005603a81091ba654bc3674011808e03342d7801b09aa000400880750166040408494a9007e017c031903f1a6210c2007c15f036a04cc05e810d25460042001c0010e3616bca00815f0256011c04885af0b26006c8a688e11212237445484d5011a000c03a81090cfe1b3c17f8493072211dc4f7400380ea011c2c985af0036453446e88a909aa000408480030cfe003c17f827d092254bc1c88d6f07fe16942ad849c801f011c2c985af0036453446e88a92a5e366a005c0010e3606340da8133013a281c00c400980021c6c1c8815f0915001e2018001801206fc0058001001e001c117400f8016003406c80088003002c006800900ea076c023800b001a01d4333800109a2008400481bf045e19843e486df12464e340eb840a8003002c006800901b2169c00481bf000208bc3e482668017011c01080150012000400585af001e1ef400f85548017011c0108009037e006c00581c6804300940068020804b011c0048c8701dd0086643800901b2086200ac021002a03540048219001a036200ac0210b5e00240df8c870386075c00480210b5e06fc64381c3000203940c2922d0d0a0f6c06980150159008600480010f7a006c64383c7003f075c0c2912a802b011c33781411911002600080090036005419d80d505d6144406685a7054a03d200ac0470012005400f82f9045e006c00580790619007e0238009002a006c005813f0619005600a83ef03fa011c00d800b002a0fac066800107de008427a801f032200949448157166603b4082812f0809009602380150036002c1f581f9019900860238191019a13640558a8b07be496434984a701b9007e02386df019a13642c98ce711be235c38a90670eae06540c540158b4e00540a48000802f0a4c0854015819a140c0db80a2801300040458047003e005400080090676005c1868c8705f216845f883190aae02bc19081f506de1c541b0814101c1005e0238c8705f2146c2d08773000e19843e4806f002e199c36f85f504ce1a1c26c836f0c6e46d200fc7bd271a011c00085a10f7a099c00f833b07e203044b2814101b60f6a00fc5a10f7a099c3df8017004201b400f831912ca0f8a010cc8705f225940c5401f808e18dc26888a3156e050436f80c10cc20c3200bc0cd030a0dfc1864009808e321c00a833b05f200242ab820b01a62fc40168027061900566438001019a03044b291850282022c0b18047002a0f6c06d83f0802b011c00a818b17e2102a00ac04700da228c204836f0e2a0d82004c0470b42321c000833b0a360be400480070cc21f2412980f10dbe067c090802d01a50026023833b190e0be428d8001061a16c43af800901a62fc40454009808e166c0b1926b028a532437e80ad07fe1b7c41a84d90efa) (q (ReplayFast.packedGroup 5 0x55c02d400f808e000c3af859b0cde0024643801b000215a400284d9000e0bec008400d8012321c002800d00320e32006c69b000200242b48edd0006484c410815702da4502004c0011aee001c0028009025e000400d800d002e003c0ee871b09f2004c205855b057a05ec0924013808e000c3af866f000a136400382fb00024f6446e80150cfe020a007c00d001607e4002400d808e002c00d8007000a002409780010a060fac1c6871b13421084006800f022606ac00e8083009600a4047801319b2083c4dc400f808e003400d800500120e3400583eb1342108400380010cde1c6c1e08503025e01ac00f82370026003c0b0805701d602fc5f4810303e6020c0f0401f808e001426c80070006374c6d28db5166a0e046c24013808e001c002800107d6000c3af859b0cde006c09784d905f61a1c365890511821df436f8b330e9e1eac009400f808e006c00289a10842000438d8503096612d423f852d085a085a006c3c100aa0012004c00700120c1c0028003001a03a40fc83ea801335dc0004005800235dc0f180cd0009001e00180011aee576400383eb01d201d40008d77000e002419181d7001e0f02008c81f1046230448480f9264900260008d77000e000c00495d907d603a420c83e1002603ca003c001000e033400795d9000601d407485d4800f011c26a80010012576420c8d77002206441f081a100260d5c079800702120c0c7c4401183f6003e000871b0ad2055c39280092bb210640019579007a053c8a7805b0262010c14880590dee089c0d98e7705e5002600080090f7a08fa004c0012bb2011c00180011aee00241c683eb0cde003c38d801f0106156c008401f808e000c1f5866f001e000400f8021277608b4a4f801180220fca010c04709a20fac33780010dbe248c28c83f2803f011c00183eb0cde003c0008419009600a40ff824300ea07a404b89a10a020f04210824902ee0152007c03102d5002600788750012033400f80bf00020084ad6871b07be0844039954b12b251b410d4021800256b464e871b0006533432194530e8e043a007c0470012033400f80bf016e1354000871b0832000c010866f0ebe008c180851903fe0e440078529063a0f7c2f186df021d008e38d8d771f12340410a40218012033400f80011aee0e6c0fc80bf083202dc4bf800102b2079400883e2803f011c00f80028013011c0018009003f0414028839b0332573a00ec1ab009600e2004c419002e00042b48075016e02fc03b8081029a002200cc1db0625005e0fd80011aee001603a8003020a042409c8004802b011c33784d50b26237447088c112121df403e923c801f) (ReplayFast.packedGroup 2 0x20024ac280470012321c00d80010ad23b7400284d9000e0bec001800b0ebe0034191871b002a08f2006c047001600040048c87000a003400d80030022108438d89a1018e003c1c694bf02960b8a008c1db0009002e002800b006d00360048001000e0014006829f025e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39465 : (runProg 6 (evenMask 217) (s39465,get4 s39465 0) p39465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 53] [40] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6513 := (m.poolC false [24, 51] [40] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h56 h70 h78 h84 h90 h92 h94 h102 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39465 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R Z7787 u94 94),(R u1 Z3 1)⟩,⟨(R u90 (R u84 Z923 84) 90),Z4520,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1742,(R Z5544 u32 32),Z1742,Z1742⟩,⟨(R u49 Z2531 49),Z7106,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3601,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1110,Z4779,Z1110,Z1110⟩,⟨(R u109 Z1931 109),(R Z5786 u32 32),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2784 u102 102) u120 120),Z7419,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z352,Z3823,Z352,Z352⟩,⟨(R u56 Z1211 56),(R Z4958 u102 102),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6478,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u90 Z2985 90),Z7563,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z559,(R Z4081 u32 32),Z559,Z559⟩,⟨Z1471,(R Z5248 u32 32),Z1471,Z1471⟩,⟨(R u109 Z2322 109),Z6810,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3181,Z7667,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3463,Z7811,(R u65 Z27 65)⟩,⟨Z980,(R Z4572 u32 32),Z980,Z980⟩,⟨(R u43 Z1789 43),Z5660,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),Z7154,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3654,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1149,Z4824,Z1149,Z1149⟩,⟨Z2021,Z5866,Z2021,Z2021⟩,⟨(R u56 Z2842 56),(R Z7452 u92 92),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z385,Z3862,Z385,Z385⟩,⟨(R Z1276 u26 26),(R Z4994 u102 102),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2216 43),(R Z6597 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7589 u92 92),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z618,Z4206,Z618,Z618⟩,⟨(R (R (R Z1540 u14 14) u26 26) u32 32),Z5293,(R (R (R Z1540 u14 14) u26 26) u32 32),(R (R (R Z1540 u14 14) u26 26) u32 32)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6828,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u127 Z3238 127),(R Z7696 u92 92),(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3517,Z7841,(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z4640 u102 102),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1851,(R Z5711 u32 32),Z1851,Z1851⟩,⟨Z2668,(R Z7217 u92 92),Z2668,Z2668⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z3710,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1166,Z4869,Z1166,Z1166⟩,⟨Z2053,Z6218,Z2053,Z2053⟩,⟨(R u56 Z2858 56),Z7480,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z459,Z3976,Z459,Z459⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z5018 u32 32),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨Z2242,Z6697,Z2242,Z2242⟩,⟨Z3077,Z7612,Z3077,Z3077⟩⟩,⟨⟨(R u16 Z726 16),(R Z4330 u32 32),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u127 Z1602 127),(R Z5456 u102 102),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6856,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3276,(R (R Z7737 u92 92) u94 94),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3555,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1082,Z4737,Z1082,Z1082⟩,⟨Z1876,(R Z5758 u32 32),Z1876,Z1876⟩,⟨(R u113 Z2725 113),(R Z7264 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z333,Z3761,Z333,Z333⟩,⟨Z1188,Z4922,Z1188,Z1188⟩,⟨(R u56 Z2069 56),Z6418,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2947,Z7505,Z2947,Z2947⟩⟩,⟨⟨(R u78 Z503 78),(R Z4020 u102 102),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1403,Z5049,Z1403,Z1403⟩,⟨(R u107 Z2274 107),Z6760,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z7632,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨(R (R u16 (R Z803 u14 14) 16) u32 32),(R Z4384 u32 32),(R (R u16 (R Z803 u14 14) 16) u32 32),(R (R u16 (R Z803 u14 14) 16) u32 32)⟩,⟨(R u127 Z1618 127),(R Z5485 u102 102),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u113 Z2514 113),Z6880,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3320,(R Z7766 u92 92),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R Z7791 u94 94),(R u1 Z9 1)⟩,⟨Z936,Z4544,Z936,Z936⟩,⟨Z1754,(R Z5549 u32 32),Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z7116,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3609,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1121 u6 6),Z4801,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1955,Z5797,Z1955,Z1955⟩,⟨(R u56 Z2790 56),(R Z7425 u94 94),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z360,Z3829,Z360,Z360⟩,⟨Z1229,Z4964,Z1229,Z1229⟩,⟨Z2177,Z6518,Z2177,Z2177⟩,⟨(R u90 Z2990 90),(R Z7569 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u16 Z577 16),Z4088,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1490,Z5265,Z1490,Z1490⟩,⟨(R u109 Z2326 109),Z6814,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3186,Z7674,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,Z7820,(R u65 Z32 65)⟩,⟨(R u84 Z1019 84),(R Z4584 u32 32),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u107 Z1818 107),(R Z5665 u32 32),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),Z7161,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3672,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1153,Z4847,Z1153,Z1153⟩,⟨Z2035,(R Z5994 u94 94),Z2035,Z2035⟩,⟨(R u56 Z2846 56),(R Z7456 u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u70 Z392 70),Z3868,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u90 Z1281 90),(R Z5002 u32 32),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2225 43),Z6613,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3045 107),(R Z7596 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4216 u32 32),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u32 32),Z5305,(R (R (R Z1545 u14 14) u26 26) u32 32),(R (R (R Z1545 u14 14) u26 26) u32 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6842 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u127 Z3244 127),Z7711,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,Z7845,(R u65 Z70 65)⟩,⟨Z1051,Z4664,Z1051,Z1051⟩,⟨Z1858,Z5720,Z1858,Z1858⟩,⟨(R Z2675 u120 120),Z7224,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z310,Z3716,Z310,Z310⟩,⟨Z1176,(R Z4876 u102 102),Z1176,Z1176⟩,⟨(R u56 Z2057 56),(R Z6314 u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2863 56),Z7484,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3996,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1360,Z5026,Z1360,Z1360⟩,⟨(R u43 Z2246 43),(R Z6739 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3092,Z7619,Z3092,Z3092⟩⟩,⟨⟨Z764,(R Z4338 u102 102),Z764,Z764⟩,⟨Z1606,(R (R Z5465 u32 32) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2495 49),Z6863,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u127 Z3293 127),(R Z7744 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z139,Z3574,Z139,Z139⟩,⟨Z1091,(R Z4743 u102 102),Z1091,Z1091⟩,⟨Z1882,(R (R Z5763 u32 32) u102 102),Z1882,Z1882⟩,⟨(R u56 Z2738 56),Z7279,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z340,Z3765,Z340,Z340⟩,⟨Z1192,Z4928,Z1192,Z1192⟩,⟨Z2093,Z6430,Z2093,Z2093⟩,⟨Z2958,(R Z7527 u92 92),Z2958,Z2958⟩⟩,⟨⟨(R u43 Z522 43),Z4031,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1409 u92 92),Z5211,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2278 107),Z6786,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7650 u92 92),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4402,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1673 u92 92) u94 94),Z5496,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u113 Z2518 113),Z7069,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3327,(R Z7774 u94 94),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,(R Z7795 u94 94),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),(R (R Z4558 u32 32) u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1772,Z5569,Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R Z7138 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3632,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1128,Z4807,Z1128,Z1128⟩,⟨(R Z1966 u6 6),(R Z5823 u102 102),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2813 u63 63),Z7429,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u16 Z370 16),Z3843,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1235,(R Z4971 u102 102),Z1235,Z1235⟩,⟨Z2195,(R Z6574 u94 94),Z2195,Z2195⟩,⟨Z2999,Z7573,Z2999,Z2999⟩⟩,⟨⟨Z589,Z4100,Z589,Z589⟩,⟨Z1506,(R Z5271 u32 32),Z1506,Z1506⟩,⟨(R u45 Z2330 45),(R Z6819 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3198,Z7678,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,Z7828,(R u1 Z38 1)⟩,⟨(R u84 Z1027 84),Z4604,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1833,(R Z5682 u102 102),Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z7168,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1158,(R Z4859 u32 32),Z1158,Z1158⟩,⟨(R Z2044 u111 111),Z6014,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u56 Z2850 56),Z7464,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z406,Z3876,Z406,Z406⟩,⟨(R u90 Z1287 90),Z5007,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2230 107),Z6658,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3063,(R Z7600 u94 94),Z3063,Z3063⟩⟩,⟨⟨(R u109 Z659 109),Z4232,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1586,(R Z5421 u32 32),Z1586,Z1586⟩,⟨(R u16 Z2455 16),(R Z6848 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u127 Z3255 127),Z7720,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3534,Z7849,(R u1 Z91 1)⟩,⟨Z1064,Z4688,Z1064,Z1064⟩,⟨Z1864,Z5738,Z1864,Z1864⟩,⟨(R u49 Z2700 49),Z7234,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z324,Z3722,Z324,Z324⟩,⟨Z1180,Z4884,Z1180,Z1180⟩,⟨(R u56 Z2061 56),Z6350,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2893,Z7489,Z2893,Z2893⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4008,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1368,(R Z5031 u102 102),Z1368,Z1368⟩,⟨(R u43 Z2250 43),Z6743,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3101 u92 92),Z7623,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4350,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1610,(R Z5470 u32 32),Z1610,Z1610⟩,⟨(R u113 Z2506 113),Z6869,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u127 Z3300 127),(R Z7755 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z163,Z3582,Z163,Z163⟩,⟨Z1096,Z4749,Z1096,Z1096⟩,⟨Z1887,(R Z5769 u32 32),Z1887,Z1887⟩,⟨(R u56 Z2749 56),(R Z7402 u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z344,Z3773,Z344,Z344⟩,⟨Z1196,Z4932,Z1196,Z1196⟩,⟨(R Z2100 u120 120),Z6438,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2971 u26 26),(R Z7536 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u107 Z545 107),Z4043,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R Z1434 u20 20) u26 26) u32 32),Z5216,(R (R (R Z1434 u20 20) u26 26) u32 32),(R (R (R Z1434 u20 20) u26 26) u32 32)⟩,⟨(R u45 Z2300 45),Z6793,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3151 109),(R Z7654 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4472,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z5506,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨Z2522,(R Z7086 u94 94),Z2522,Z2522⟩,⟨Z3337,(R Z7778 u94 94),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,Z7799,(R u65 Z23 65)⟩,⟨(R u84 Z969 84),(R Z4568 u32 32),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1780 u102 102),Z5579,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2575,(R Z7142 u94 94),Z2575,Z2575⟩⟩,⟨⟨Z189,Z3641,Z189,Z189⟩,⟨(R u70 Z1137 70),(R Z4816 u32 32),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2006,Z5844,Z2006,Z2006⟩,⟨(R u127 Z2831 127),(R (R Z7444 u92 92) u94 94),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z376 u6 6),Z3858,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨(R u84 Z1244 84),Z4977,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2204,(R Z6585 u94 94),Z2204,Z2204⟩,⟨(R u107 Z3028 107),Z7583,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4116,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1515 u94 94),Z5280,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2335 45),Z6824,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3207 u94 94),Z7683,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,Z7836,(R u1 Z45 1)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z4626 u102 102),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1841,Z5700,Z1841,Z1841⟩,⟨(R Z2652 u20 20),(R Z7193 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3686,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1162,(R Z4863 u32 32),Z1162,Z1162⟩,⟨Z2049,Z6122,Z2049,Z2049⟩,⟨(R u56 Z2854 56),Z7474,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1342 90),(R (R Z5013 u32 32) u102 102),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2238 107),Z6678,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3073,(R Z7604 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4246,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1597 u32 32) u63 63),Z5449,(R (R Z1597 u32 32) u63 63),(R (R Z1597 u32 32) u63 63)⟩,⟨(R Z2482 u111 111),(R Z6852 u94 94),(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R (R Z7733 u92 92) u94 94),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1070,Z4704,Z1070,Z1070⟩,⟨Z1870,(R (R Z5753 u32 32) u102 102),Z1870,Z1870⟩,⟨(R u113 Z2714 113),(R Z7259 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z329,Z3756,Z329,Z329⟩,⟨Z1184,Z4892,Z1184,Z1184⟩,⟨(R u56 Z2065 56),Z6402,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u113 Z2934 113),Z7494,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4012 u32 32),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1384,Z5042,Z1384,Z1384⟩,⟨(R u107 Z2270 107),Z6751,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3105,Z7627,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z784 16),Z4362,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u127 Z1614 127),Z5478,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2510 113),Z6873,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3309,(R Z7762 u92 92),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3591,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1102,Z4773,Z1102,Z1102⟩,⟨(R u45 Z1892 45),(R Z5776 u32 32),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2778,Z7415,Z2778,Z2778⟩⟩,⟨⟨Z348,Z3797,Z348,Z348⟩,⟨Z1200,Z4954,Z1200,Z1200⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6454 u92 92),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2978,Z7558,Z2978,Z2978⟩⟩,⟨⟨(R u107 Z554 107),Z4064,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1466,(R Z5225 u32 32),Z1466,Z1466⟩,⟨(R u109 Z2314 109),Z6802,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3173,(R Z7658 u94 94),Z3173,Z3173⟩⟩,⟨⟨(R Z906 u20 20),Z4492,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5532 u32 32),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7097 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3352,(R Z7783 u94 94),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3366,(R Z7788 u94 94),(R u1 Z4 1)⟩,⟨(R u90 (R u84 Z924 84) 90),(R Z4524 u102 102),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1743,(R Z5545 u32 32),Z1743,Z1743⟩,⟨(R u49 Z2532 49),(R Z7109 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z176,Z3602,Z176,Z176⟩,⟨Z1113,Z4781,Z1113,Z1113⟩,⟨(R Z1939 u102 102),(R Z5789 u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2785 u102 102),Z7421,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z353,Z3826,Z353,Z353⟩,⟨(R u56 Z1217 56),Z4960,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2155,Z6482,Z2155,Z2155⟩,⟨(R u90 Z2987 90),Z7565,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z565,(R Z4082 u32 32),Z565,Z565⟩,⟨Z1472,Z5253,Z1472,Z1472⟩,⟨(R u109 Z2323 109),Z6811,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3182,Z7668,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3464,Z7813,(R u65 Z28 65)⟩,⟨Z988,(R Z4578 u32 32),Z988,Z988⟩,⟨(R u43 Z1804 43),Z5661,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2591 49),Z7158,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3656,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1150,(R Z4839 u32 32),Z1150,Z1150⟩,⟨Z2025,Z5903,Z2025,Z2025⟩,⟨(R u56 Z2843 56),(R Z7453 u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z386,Z3863,Z386,Z386⟩,⟨(R Z1278 u26 26),Z4996,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2217 43),(R Z6598 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3041 107),(R Z7592 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z634 45),Z4208,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1541 u26 26) u32 32),Z5295,(R (R Z1541 u26 26) u32 32),(R (R Z1541 u26 26) u32 32)⟩,⟨(R u109 Z2361 109),(R Z6830 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u127 Z3239 127),(R Z7701 u94 94),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3519,Z7842,(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z4644 u102 102),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1852,(R Z5712 u32 32),Z1852,Z1852⟩,⟨(R u84 Z2669 84),(R Z7218 u94 94),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z300,Z3712,Z300,Z300⟩,⟨Z1167,Z4870,Z1167,Z1167⟩,⟨Z2054,Z6229,Z2054,Z2054⟩,⟨(R u56 Z2859 56),Z7481,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z463,Z3983,Z463,Z463⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z5019 u32 32),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u43 Z2243 43),Z6698,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3078,Z7613,Z3078,Z3078⟩⟩,⟨⟨(R u16 Z727 16),(R Z4331 u32 32),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1603,Z5459,Z1603,Z1603⟩,⟨(R u49 Z2490 49),Z6857,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u56 Z3278 56),(R (R Z7738 u92 92) u94 94),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3557,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1083,Z4739,Z1083,Z1083⟩,⟨Z1877,(R Z5759 u32 32),Z1877,Z1877⟩,⟨(R u113 Z2726 113),Z7272,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z334,Z3762,Z334,Z334⟩,⟨Z1189,Z4923,Z1189,Z1189⟩,⟨Z2080,Z6422,Z2080,Z2080⟩,⟨Z2949,Z7506,Z2949,Z2949⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4024,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1404,Z5054,Z1404,Z1404⟩,⟨(R u107 Z2275 107),Z6780,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3137 109),(R Z7634 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4388,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1619,(R Z5486 u102 102),Z1619,Z1619⟩,⟨(R u113 Z2515 113),Z6882,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,(R Z7767 u92 92),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3388,(R Z7792 u94 94),(R u1 Z12 1)⟩,⟨(R Z957 u20 20),Z4548,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1755,Z5554,Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z7117,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3610,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u70 Z1124 70),(R Z4803 u32 32),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1960,Z5802,Z1960,Z1960⟩,⟨(R u56 Z2791 56),Z7426,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u16 Z361 16),Z3830,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1230,Z4968,Z1230,Z1230⟩,⟨Z2178,Z6522,Z2178,Z2178⟩,⟨(R u90 Z2991 90),Z7570,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z579,(R Z4090 u102 102),Z579,Z579⟩,⟨Z1503,(R Z5268 u32 32),Z1503,Z1503⟩,⟨(R u109 Z2327 109),Z6816,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3189,Z7675,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,Z7822,(R u65 Z34 65)⟩,⟨(R u84 Z1021 84),(R Z4592 u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u107 Z1819 107),(R Z5666 u32 32),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),Z7162,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3674,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1154,(R Z4849 u32 32),Z1154,Z1154⟩,⟨Z2038,Z6005,Z2038,Z2038⟩,⟨(R u56 Z2847 56),(R Z7457 u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u70 Z395 70),Z3873,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u90 Z1283 90),Z5003,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2226 107),Z6625,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3052,(R Z7597 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4220,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1572,Z5310,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6844 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u127 Z3246 127),Z7713,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3527,Z7846,(R u65 Z71 65)⟩,⟨Z1056,Z4668,Z1056,Z1056⟩,⟨Z1859,Z5722,Z1859,Z1859⟩,⟨Z2681,(R Z7228 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z320,Z3718,Z320,Z320⟩,⟨Z1177,(R Z4877 u102 102),Z1177,Z1177⟩,⟨Z2058,Z6326,Z2058,Z2058⟩,⟨(R u56 Z2864 56),Z7485,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4003,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1361,Z5027,Z1361,Z1361⟩,⟨(R u43 Z2247 43),Z6740,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3095,Z7620,Z3095,Z3095⟩⟩,⟨⟨Z767,(R Z4340 u102 102),Z767,Z767⟩,⟨(R u127 Z1607 127),(R Z5466 u32 32),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u49 Z2496 49),Z6864,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u127 Z3294 127),(R Z7748 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨Z1093,Z4745,Z1093,Z1093⟩,⟨Z1884,(R (R Z5765 u32 32) u102 102),Z1884,Z1884⟩,⟨(R u56 Z2746 56),Z7286,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z341,Z3767,Z341,Z341⟩,⟨Z1193,(R Z4929 u102 102),Z1193,Z1193⟩,⟨(R (R Z2096 u102 102) u120 120),Z6433,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨Z2960,(R Z7533 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u43 Z531 43),Z4032,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1410 u92 92),(R Z5212 u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2294,Z6787,Z2294,Z2294⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7651 u92 92),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4404,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5497,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2519 113),(R Z7073 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,(R Z7775 u94 94),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,(R Z7796 u94 94),(R u65 Z20 65)⟩,⟨Z962,(R (R Z4560 u32 32) u102 102),Z962,Z962⟩,⟨Z1773,Z5572,Z1773,Z1773⟩,⟨(R u113 Z2556 113),(R Z7139 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z185,Z3633,Z185,Z185⟩,⟨(R u70 Z1131 70),Z4808,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1967 u6 6),(R Z5825 u102 102),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u127 Z2827 127),Z7430,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u16 Z371 16),Z3847,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u84 Z1238 84),Z4972,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2201,(R Z6578 u94 94),Z2201,Z2201⟩,⟨(R u43 Z3002 43),Z7574,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z593,Z4102,Z593,Z593⟩,⟨Z1507,(R Z5272 u32 32),Z1507,Z1507⟩,⟨(R u45 Z2331 45),(R Z6820 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3201,Z7679,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,Z7829,(R u1 Z39 1)⟩,⟨(R u84 Z1028 84),Z4612,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1837,(R Z5685 u102 102),Z1837,Z1837⟩,⟨Z2626,Z7169,Z2626,Z2626⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3682,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1159,(R (R Z4860 u32 32) u102 102),Z1159,Z1159⟩,⟨(R Z2046 u111 111),Z6018,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u56 Z2851 56),Z7468,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u1 Z414 1),Z3877,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1290 90),Z5009,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u107 Z2232 107),Z6670,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3065,(R Z7601 u94 94),Z3065,Z3065⟩⟩,⟨⟨(R u109 Z660 109),Z4234,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1589,Z5426,Z1589,Z1589⟩,⟨Z2456,(R Z6849 u94 94),Z2456,Z2456⟩,⟨(R u127 (R Z3258 u111 111) 127),Z7722,(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,Z7850,(R u1 Z100 1)⟩,⟨Z1065,Z4698,Z1065,Z1065⟩,⟨Z1866,Z5744,Z1866,Z1866⟩,⟨(R u113 Z2708 113),(R (R Z7248 u92 92) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z325,Z3733,Z325,Z325⟩,⟨Z1181,Z4886,Z1181,Z1181⟩,⟨Z2062,Z6354,Z2062,Z2062⟩,⟨(R u49 Z2902 49),Z7490,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4009 u32 32),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1369,(R Z5034 u102 102),Z1369,Z1369⟩,⟨(R u43 Z2251 43),Z6744,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3102 u92 92),Z7624,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4352,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u127 Z1611 127),(R Z5471 u32 32),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2507 113),Z6870,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3302,(R Z7758 u92 92),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3585,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1097,Z4769,Z1097,Z1097⟩,⟨Z1888,(R Z5771 u32 32),Z1888,Z1888⟩,⟨(R u56 Z2750 56),Z7411,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z345,Z3774,Z345,Z345⟩,⟨Z1197,Z4934,Z1197,Z1197⟩,⟨(R (R Z2101 u102 102) u120 120),Z6442,(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R Z2972 u26 26),(R Z7538 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u107 Z547 107),Z4044,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1435 u20 20) u26 26) u32 32),Z5217,(R (R (R Z1435 u20 20) u26 26) u32 32),(R (R (R Z1435 u20 20) u26 26) u32 32)⟩,⟨(R u45 Z2309 45),Z6794,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3158,(R Z7655 u94 94),Z3158,Z3158⟩⟩,⟨⟨Z883,(R Z4476 u32 32),Z883,Z883⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5521,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),Z7089,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3339,(R Z7779 u94 94),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3439,Z7803,(R u65 Z24 65)⟩,⟨(R u84 Z970 84),(R Z4569 u32 32),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1781,Z5584,Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R Z7144 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,Z3649,Z194,Z194⟩,⟨(R u70 Z1140 70),Z4820,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2017,Z5854,Z2017,Z2017⟩,⟨(R u127 Z2833 127),(R Z7448 u92 92),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R u70 Z380 70),Z3859,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1251 u120 120),Z4991,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2206,(R Z6586 u94 94),Z2206,Z2206⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7584,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R Z615 u92 92),Z4194,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1516 u94 94),(R Z5286 u102 102),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2337 45),Z6825,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3208 u94 94),Z7684,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3503,Z7837,(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z4628 u102 102),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1847,(R Z5708 u32 32),Z1847,Z1847⟩,⟨Z2662,Z7199,Z2662,Z2662⟩⟩,⟨⟨(R u70 Z285 70),Z3688,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1163,(R Z4865 u32 32),Z1163,Z1163⟩,⟨Z2050,(R Z6134 u94 94),Z2050,Z2050⟩,⟨(R u56 Z2855 56),Z7475,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3895,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1343 90),(R Z5014 u32 32),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2239 107),Z6682,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3074,Z7608,Z3074,Z3074⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4248,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1599,Z5451,Z1599,Z1599⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z6853 u94 94),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7734 u92 92) u94 94),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1071,Z4724,Z1071,Z1071⟩,⟨Z1873,(R Z5754 u32 32),Z1873,Z1873⟩,⟨(R u113 Z2718 113),(R Z7260 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z330,Z3758,Z330,Z330⟩,⟨Z1185,Z4895,Z1185,Z1185⟩,⟨(R u56 Z2066 56),Z6406,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u113 Z2937 113),Z7497,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u90 Z499 90),Z4015,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1385,Z5044,Z1385,Z1385⟩,⟨(R u107 Z2271 107),Z6752,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u45 Z3111 45),Z7628,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u16 Z786 16),Z4364,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1615,Z5479,Z1615,Z1615⟩,⟨(R u113 Z2511 113),Z6874,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3316 u120 120),(R Z7763 u92 92),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z172,Z3594,Z172,Z172⟩,⟨Z1104,(R Z4774 u32 32),Z1104,Z1104⟩,⟨(R u45 Z1898 45),(R Z5777 u32 32),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2781 u102 102) u120 120),Z7416,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z349,Z3799,Z349,Z349⟩,⟨Z1201,Z4955,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6458 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u90 Z2979 90),Z7560,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u107 Z556 107),Z4068,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1467,(R Z5227 u102 102),Z1467,Z1467⟩,⟨(R u109 Z2315 109),Z6806,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3176,(R Z7659 u94 94),Z3176,Z3176⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4496,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5537,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7098 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3353,(R Z7784 u94 94),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R Z7789 u94 94),(R u1 Z5 1)⟩,⟨(R u90 Z926 90),Z4532,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1748,(R Z5546 u32 32),Z1748,Z1748⟩,⟨(R u113 Z2549 113),Z7112,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3604,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1118 u6 6),Z4782,(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨Z1944,(R Z5791 u102 102),Z1944,Z1944⟩,⟨(R (R Z2786 u102 102) u120 120),Z7422,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z358 16),Z3827,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1222 u20 20) u32 32),Z4961,(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2175,(R Z6498 u94 94),Z2175,Z2175⟩,⟨(R u90 Z2988 90),Z7567,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4083 u32 32),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1477,(R Z5258 u32 32),Z1477,Z1477⟩,⟨(R u109 Z2324 109),Z6812,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3184,Z7669,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3472,Z7816,(R u65 Z29 65)⟩,⟨(R u84 Z1016 84),(R Z4580 u32 32),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1807,(R Z5663 u32 32),Z1807,Z1807⟩,⟨(R u113 Z2602 113),Z7159,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3658,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1151,Z4843,Z1151,Z1151⟩,⟨Z2026,Z5978,Z2026,Z2026⟩,⟨(R u56 Z2844 56),(R Z7454 u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z389,Z3864,Z389,Z389⟩,⟨(R Z1279 u26 26),Z4997,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2222 43),Z6606,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7593 u92 92),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u45 Z637 45),Z4212,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u32 32),Z5298,(R (R (R Z1542 u14 14) u26 26) u32 32),(R (R (R Z1542 u14 14) u26 26) u32 32)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6833,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u127 Z3241 127),(R Z7704 u94 94),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3521,Z7843,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1042,Z4652,Z1042,Z1042⟩,⟨Z1853,(R Z5714 u32 32),Z1853,Z1853⟩,⟨(R u84 Z2670 84),Z7221,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z308,Z3713,Z308,Z308⟩,⟨Z1172,Z4871,Z1172,Z1172⟩,⟨(R u56 Z2055 56),Z6298,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2860 56),Z7482,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z474,Z3984,Z474,Z474⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5021 u102 102),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2244 43),Z6702,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3083,Z7614,Z3083,Z3083⟩⟩,⟨⟨(R u16 Z732 16),(R Z4332 u32 32),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1604,Z5461,Z1604,Z1604⟩,⟨(R u49 Z2491 49),Z6858,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u56 Z3281 56),(R (R Z7739 u92 92) u94 94),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1089,Z4740,Z1089,Z1089⟩,⟨Z1879,(R (R Z5761 u32 32) u102 102),Z1879,Z1879⟩,⟨Z2731,Z7274,Z2731,Z2731⟩⟩,⟨⟨Z335,Z3763,Z335,Z335⟩,⟨Z1190,Z4926,Z1190,Z1190⟩,⟨Z2082,Z6426,Z2082,Z2082⟩,⟨Z2952,Z7508,Z2952,Z2952⟩⟩,⟨⟨(R u90 Z505 90),Z4026,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1407 u92 92),Z5208,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2276 107),Z6781,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3139 109),(R (R Z7643 u92 92) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4392 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1660,Z5489,Z1660,Z1660⟩,⟨(R u113 Z2516 113),Z6883,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3322,(R Z7768 u92 92),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3393,(R Z7793 u94 94),(R u1 Z16 1)⟩,⟨(R Z958 u20 20),(R Z4554 u32 32),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1756,(R Z5561 u102 102),Z1756,Z1756⟩,⟨(R u113 Z2553 113),(R (R Z7128 u92 92) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z182,Z3613,Z182,Z182⟩,⟨Z1125,Z4804,Z1125,Z1125⟩,⟨Z1964,Z5809,Z1964,Z1964⟩,⟨(R u56 Z2793 56),Z7427,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u16 Z362 16),Z3831,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u84 Z1232 84),(R Z4969 u32 32),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2179,(R (R Z6534 u92 92) u94 94),Z2179,Z2179⟩,⟨(R u90 Z2992 90),Z7571,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4092 u102 102),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1504,(R (R Z5269 u32 32) u102 102),Z1504,Z1504⟩,⟨(R (R u109 Z2328 109) u111 111),Z6817,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3195,Z7676,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z7823,Z35⟩,⟨(R u84 Z1022 84),Z4596,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u107 Z1827 107),(R Z5667 u32 32),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),Z7164,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3675,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1155,Z4853,Z1155,Z1155⟩,⟨Z2041,Z6006,Z2041,Z2041⟩,⟨(R u56 Z2848 56),(R Z7458 u94 94),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z398,Z3874,Z398,Z398⟩,⟨(R u90 Z1284 90),(R Z5004 u102 102),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2228 107),Z6630,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3057,(R Z7598 u94 94),Z3057,Z3057⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4224 u102 102),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1583,Z5419,Z1583,Z1583⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6846 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u127 Z3250 127),Z7718,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z88,Z3531,Z7847,Z88⟩,⟨Z1057,Z4676,Z1057,Z1057⟩,⟨Z1862,(R Z5727 u102 102),Z1862,Z1862⟩,⟨(R u49 Z2688 49),(R Z7229 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z321,Z3719,Z321,Z321⟩,⟨Z1178,(R Z4878 u102 102),Z1178,Z1178⟩,⟨(R u56 Z2059 56),Z6334,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2865 56),Z7487,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u78 Z486 78),Z4004,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1362,(R Z5029 u102 102),Z1362,Z1362⟩,⟨(R u43 Z2248 43),Z6741,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3099,Z7621,Z3099,Z3099⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4346,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u127 Z1608 127),(R Z5467 u32 32),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u49 Z2499 49),Z6865,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u127 Z3296 127),(R Z7750 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z159,Z3578,Z159,Z159⟩,⟨Z1094,Z4746,Z1094,Z1094⟩,⟨Z1885,(R (R Z5766 u32 32) u102 102),Z1885,Z1885⟩,⟨(R u56 Z2747 56),Z7289,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z342,Z3769,Z342,Z342⟩,⟨Z1194,Z4930,Z1194,Z1194⟩,⟨(R (R Z2098 u102 102) u120 120),Z6434,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨Z2963,(R Z7534 u94 94),Z2963,Z2963⟩⟩,⟨⟨(R u43 Z532 43),Z4039,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1411 u92 92),Z5213,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2297 45),Z6788,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7652 u94 94),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4412,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1675 u80 80) u94 94),Z5500,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2520 113),Z7076,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3333,(R Z7776 u94 94),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z7797,(R u65 Z21 65)⟩,⟨(R u84 Z967 84),(R Z4564 u32 32),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1778 u102 102),Z5574,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2557 113),(R Z7140 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3637,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u70 Z1133 70),Z4810,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1969 u6 6),(R Z5829 u102 102),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u127 Z2828 127),Z7433,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z372,Z3849,Z372,Z372⟩,⟨(R u84 Z1239 84),Z4973,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2202,(R Z6581 u94 94),Z2202,Z2202⟩,⟨(R u43 Z3009 43),Z7576,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4104,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1513 u94 94),(R Z5274 u32 32),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2332 45),Z6822,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3205,Z7681,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,Z7833,(R u1 Z43 1)⟩,⟨(R u84 Z1031 84),Z4616,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1838,Z5693,Z1838,Z1838⟩,⟨Z2628,Z7189,Z2628,Z2628⟩⟩,⟨⟨(R u70 Z276 70),Z3683,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1160,(R Z4861 u32 32),Z1160,Z1160⟩,⟨(R Z2047 u111 111),Z6022,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u56 Z2852 56),Z7469,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1306,Z5010,Z1306,Z1306⟩,⟨(R u107 Z2233 107),Z6674,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3067,(R Z7602 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u109 Z663 109),Z4236,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1593 u32 32),(R Z5444 u32 32),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨Z2475,(R Z6850 u94 94),Z2475,Z2475⟩,⟨(R u127 (R Z3260 u111 111) 127),Z7728,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3543,Z7851,(R u1 Z104 1)⟩,⟨Z1067,Z4700,Z1067,Z1067⟩,⟨Z1867,Z5745,Z1867,Z1867⟩,⟨(R u113 Z2712 113),(R Z7253 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z326,Z3735,Z326,Z326⟩,⟨Z1182,Z4889,Z1182,Z1182⟩,⟨(R u56 Z2063 56),(R Z6366 u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2921 113),(R Z7491 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4010 u32 32),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1371,Z5037,Z1371,Z1371⟩,⟨(R u43 Z2252 43),Z6746,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3103 u92 92),Z7625,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R Z776 u111 111),Z4358,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1612,(R Z5473 u102 102),Z1612,Z1612⟩,⟨(R u113 Z2508 113),Z6871,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3303,(R Z7759 u92 92),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3586,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1099,Z4770,Z1099,Z1099⟩,⟨Z1889,(R Z5772 u32 32),Z1889,Z1889⟩,⟨Z2754,(R Z7413 u92 92),Z2754,Z2754⟩⟩,⟨⟨Z346,Z3793,Z346,Z346⟩,⟨Z1198,Z4935,Z1198,Z1198⟩,⟨Z2102,Z6446,Z2102,Z2102⟩,⟨Z2973,Z7548,Z2973,Z2973⟩⟩,⟨⟨(R u107 Z548 107),Z4056,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1437 u20 20) u26 26),Z5219,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u45 Z2310 45),(R Z6797 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3169,(R Z7656 u94 94),Z3169,Z3169⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z4484 u102 102),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5522 u32 32),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2525 49),Z7091,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3341,(R Z7781 u94 94),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,Z7804,(R u65 Z25 65)⟩,⟨(R u84 Z971 84),(R Z4570 u32 32),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1782 u102 102),(R Z5653 u32 32),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2579 49),Z7152,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3652,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1143 u94 94),Z4821,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2018,Z5855,Z2018,Z2018⟩,⟨(R Z2836 u120 120),(R Z7449 u92 92),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u70 Z382 70),Z3860,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1254,(R Z4992 u32 32),Z1254,Z1254⟩,⟨(R u43 Z2211 43),(R Z6590 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3033 107),Z7587,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4196,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1517 u94 94),(R Z5287 u102 102),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2356 109),Z6826,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3209 u94 94),Z7686,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,Z7838,(R u65 Z63 65)⟩,⟨(R u84 Z1038 84),(R Z4630 u102 102),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1849,(R (R Z5709 u32 32) u102 102),Z1849,Z1849⟩,⟨(R u84 Z2663 84),(R Z7206 u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3707,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1164,(R Z4866 u32 32),Z1164,Z1164⟩,⟨Z2051,Z6182,Z2051,Z2051⟩,⟨(R u56 Z2856 56),Z7478,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u65 Z449 65),Z3974,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1353 90),(R Z5015 u32 32),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2240 107),Z6690,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3075,Z7610,Z3075,Z3075⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4316,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1600,Z5452,Z1600,Z1600⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z6854 u94 94),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3264,(R (R Z7735 u92 92) u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3551,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1072,Z4734,Z1072,Z1072⟩,⟨Z1874,(R Z5755 u32 32),Z1874,Z1874⟩,⟨(R u113 Z2719 113),(R Z7261 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z331,Z3759,Z331,Z331⟩,⟨Z1186,Z4896,Z1186,Z1186⟩,⟨Z2067,(R Z6410 u92 92),Z2067,Z2067⟩,⟨Z2942,Z7501,Z2942,Z2942⟩⟩,⟨⟨(R u90 Z501 90),Z4016,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1397,Z5045,Z1397,Z1397⟩,⟨(R u107 Z2272 107),(R Z6755 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3113 45),Z7629,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u16 Z795 16),Z4380,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u127 Z1616 127),(R Z5481 u102 102),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u113 Z2512 113),Z6875,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3317,(R Z7764 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3596,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1106,(R Z4776 u102 102),Z1106,Z1106⟩,⟨(R u45 Z1899 45),(R Z5780 u32 32),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2782 u120 120),Z7417,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z350,Z3800,Z350,Z350⟩,⟨Z1204,(R Z4956 u32 32),Z1204,Z1204⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6470,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2982 90),Z7561,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u107 Z557 107),Z4076,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1468,Z5230,Z1468,Z1468⟩,⟨(R u109 Z2316 109),(R Z6808 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3179,Z7663,Z3179,Z3179⟩⟩,⟨⟨(R Z908 u26 26),(R Z4514 u32 32),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5542 u32 32),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),Z7101,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3355,(R Z7785 u94 94),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R Z7790 u94 94),(R u1 Z8 1)⟩,⟨(R u90 Z929 90),Z4536,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1749,(R Z5548 u32 32),Z1749,Z1749⟩,⟨(R u113 Z2550 113),Z7114,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z178,Z3606,Z178,Z178⟩,⟨(R Z1119 u6 6),Z4799,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1949,(R Z5794 u102 102),Z1949,Z1949⟩,⟨Z2787,(R Z7424 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z359,Z3828,Z359,Z359⟩,⟨(R u84 Z1228 84),Z4963,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2176,Z6513,Z2176,Z2176⟩,⟨Z2989,(R Z7568 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z576 16),(R Z4084 u32 32),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1489,Z5263,Z1489,Z1489⟩,⟨(R u109 Z2325 109),Z6813,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3185,Z7673,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3473,Z7819,(R u65 Z30 65)⟩,⟨(R u84 Z1018 84),(R Z4582 u32 32),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u107 Z1815 107),(R (R Z5664 u32 32) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),Z7160,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3671,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1152,Z4844,Z1152,Z1152⟩,⟨Z2032,Z5986,Z2032,Z2032⟩,⟨(R u56 Z2845 56),(R Z7455 u94 94),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u70 Z391 70),Z3866,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1280,Z5000,Z1280,Z1280⟩,⟨(R u43 Z2223 43),Z6609,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7595 u92 92),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4214 u32 32),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5304,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z6839 u92 92) u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u127 Z3242 127),Z7708,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,Z7844,(R u65 Z69 65)⟩,⟨Z1044,Z4656,Z1044,Z1044⟩,⟨Z1856,(R Z5715 u32 32),Z1856,Z1856⟩,⟨(R u84 Z2674 84),Z7223,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z309,Z3715,Z309,Z309⟩,⟨Z1175,Z4874,Z1175,Z1175⟩,⟨Z2056,Z6302,Z2056,Z2056⟩,⟨(R u56 Z2861 56),Z7483,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3995,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5024,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u43 Z2245 43),Z6735,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3089,Z7618,Z3089,Z3089⟩⟩,⟨⟨Z750,Z4336,Z750,Z750⟩,⟨(R u127 Z1605 127),(R Z5464 u32 32),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2492 49),Z6859,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u127 Z3291 127),(R (R Z7740 u92 92) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1090,(R Z4741 u32 32),Z1090,Z1090⟩,⟨Z1880,(R (R Z5762 u32 32) u102 102),Z1880,Z1880⟩,⟨Z2734,Z7277,Z2734,Z2734⟩⟩,⟨⟨Z336,Z3764,Z336,Z336⟩,⟨Z1191,(R Z4927 u32 32),Z1191,Z1191⟩,⟨Z2084,Z6429,Z2084,Z2084⟩,⟨Z2957,(R (R Z7522 u92 92) u94 94),Z2957,Z2957⟩⟩,⟨⟨(R u43 Z519 43),Z4028,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1408 u92 92),Z5210,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2277 107),(R Z6784 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3141 109),(R Z7648 u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4400,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5494,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2517 113),(R Z7044 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3324,(R Z7772 u94 94),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3399,(R Z7794 u94 94),(R u1 Z18 1)⟩,⟨(R Z959 u20 20),(R Z4556 u32 32),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1771,Z5567,Z1771,Z1771⟩,⟨(R u113 Z2554 113),(R Z7133 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3620,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u70 Z1127 70),(R Z4805 u102 102),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z1965 u6 6),(R Z5818 u102 102),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u56 Z2797 56),Z7428,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z363,Z3842,Z363,Z363⟩,⟨(R u84 Z1233 84),Z4970,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2180,(R Z6554 u92 92),Z2180,Z2180⟩,⟨Z2993,Z7572,Z2993,Z2993⟩⟩,⟨⟨(R u16 Z584 16),Z4096,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1505,(R Z5270 u32 32),Z1505,Z1505⟩,⟨Z2329,Z6818,Z2329,Z2329⟩,⟨Z3196,Z7677,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,Z7826,(R u1 Z37 1)⟩,⟨(R u84 Z1025 84),Z4600,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u107 Z1828 107),(R Z5670 u32 32),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),Z7167,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3677,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1156,Z4854,Z1156,Z1156⟩,⟨(R Z2043 u111 111),Z6007,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u56 Z2849 56),(R Z7460 u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R Z404 u80 80),Z3875,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u90 Z1286 90),Z5006,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2229 107),Z6638,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3061,(R Z7599 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R u109 Z657 109),Z4228,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1584,Z5420,Z1584,Z1584⟩,⟨Z2435,(R Z6847 u92 92),Z2435,Z2435⟩,⟨(R u127 Z3252 127),Z7719,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3533,Z7848,(R u1 Z89 1)⟩,⟨Z1063,Z4684,Z1063,Z1063⟩,⟨Z1863,(R Z5730 u102 102),Z1863,Z1863⟩,⟨(R u49 Z2694 49),Z7232,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z323,Z3721,Z323,Z323⟩,⟨Z1179,(R Z4881 u102 102),Z1179,Z1179⟩,⟨Z2060,Z6338,Z2060,Z2060⟩,⟨(R u56 Z2866 56),Z7488,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u90 Z488 90),Z4007,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1365,(R Z5030 u102 102),Z1365,Z1365⟩,⟨(R u43 Z2249 43),Z6742,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3100 u92 92),Z7622,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4348,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1609,(R Z5468 u32 32),Z1609,Z1609⟩,⟨(R u49 Z2505 49),Z6866,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u127 Z3297 127),(R Z7753 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3581,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1095,Z4748,Z1095,Z1095⟩,⟨Z1886,(R Z5768 u32 32),Z1886,Z1886⟩,⟨(R u56 Z2748 56),Z7291,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z343,Z3771,Z343,Z343⟩,⟨Z1195,Z4931,Z1195,Z1195⟩,⟨(R (R Z2099 u102 102) u120 120),Z6435,(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R Z2968 u26 26),(R Z7535 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u107 Z542 107),Z4040,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1423,(R Z5214 u102 102),Z1423,Z1423⟩,⟨(R u45 Z2299 45),Z6789,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3150 109),(R Z7653 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4416,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1676 u80 80) u92 92),Z5501,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2521 113),Z7078,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3335,(R Z7777 u94 94),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,Z7798,(R u65 Z22 65)⟩,⟨(R u84 Z968 84),(R Z4566 u32 32),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1779 u102 102),Z5578,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2558 113),(R Z7141 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3639,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1134,Z4811,Z1134,Z1134⟩,⟨Z1996,(R Z5830 u102 102),Z1996,Z1996⟩,⟨(R u127 Z2830 127),Z7438,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u16 Z373 16),Z3854,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1241,Z4974,Z1241,Z1241⟩,⟨Z2203,(R Z6582 u94 94),Z2203,Z2203⟩,⟨(R u43 Z3019 43),Z7577,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z613 u80 80),Z4112,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1514 u94 94),(R Z5275 u32 32),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2334 45),Z6823,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3206 u94 94),Z7682,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,Z7834,(R u1 Z44 1)⟩,⟨(R u84 Z1034 84),(R Z4624 u102 102),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1840,Z5699,Z1840,Z1840⟩,⟨(R u56 Z2645 56),Z7190,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3684,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1161,(R Z4862 u32 32),Z1161,Z1161⟩,⟨(R Z2048 u111 111),Z6118,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u56 Z2853 56),Z7470,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1341 90),(R Z5012 u32 32),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2234 107),Z6677,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3070,(R Z7603 u94 94),Z3070,Z3070⟩⟩,⟨⟨(R u109 Z664 109),Z4244,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1596 u32 32) u63 63),(R Z5446 u102 102),(R (R Z1596 u32 32) u63 63),(R (R Z1596 u32 32) u63 63)⟩,⟨Z2478,(R Z6851 u94 94),Z2478,Z2478⟩,⟨(R u127 (R Z3261 u111 111) 127),Z7729,(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3545,Z7852,(R u65 Z115 65)⟩,⟨Z1068,Z4702,Z1068,Z1068⟩,⟨Z1869,Z5750,Z1869,Z1869⟩,⟨(R u113 Z2713 113),(R Z7258 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,Z3739,Z328,Z328⟩,⟨Z1183,Z4891,Z1183,Z1183⟩,⟨Z2064,Z6382,Z2064,Z2064⟩,⟨(R u113 Z2928 113),(R Z7492 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4011 u32 32),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1383,Z5040,Z1383,Z1383⟩,⟨(R u107 Z2269 107),Z6747,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3104 u92 92),Z7626,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u16 Z782 16),Z4360,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u127 Z1613 127),Z5476,(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u113 Z2509 113),Z6872,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3306,(R Z7760 u92 92),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3589,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1100,Z4772,Z1100,Z1100⟩,⟨Z1890,(R Z5774 u32 32),Z1890,Z1890⟩,⟨Z2769,(R Z7414 u94 94),Z2769,Z2769⟩⟩,⟨⟨Z347,Z3794,Z347,Z347⟩,⟨Z1199,Z4952,Z1199,Z1199⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6450,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u90 Z2976 90),Z7556,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u107 Z551 107),Z4062,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1439 u20 20) u26 26) u32 32),Z5220,(R (R (R Z1439 u20 20) u26 26) u32 32),(R (R (R Z1439 u20 20) u26 26) u32 32)⟩,⟨(R u45 Z2312 45),Z6800,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3171,(R Z7657 u94 94),Z3171,Z3171⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z4488,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5527,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2526 49),Z7095,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,(R Z7782 u94 94),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,Z7807,(R u65 Z26 65)⟩,⟨Z979,(R Z4571 u32 32),Z979,Z979⟩,⟨Z1784,Z5658,Z1784,Z1784⟩,⟨(R u49 Z2587 49),Z7153,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z218 u6 6),Z3653,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1148,Z4823,Z1148,Z1148⟩,⟨Z2020,Z5860,Z2020,Z2020⟩,⟨(R u56 Z2841 56),(R Z7451 u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u70 Z383 70),Z3861,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R Z1275 u26 26),Z4993,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2213 43),(R Z6594 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3035 107),(R (R Z7588 u92 92) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4200,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1528,(R Z5290 u102 102),Z1528,Z1528⟩,⟨(R u109 Z2358 109),Z6827,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3210 u94 94),(R Z7693 u92 92),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,Z7839,(R u65 Z65 65)⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z4632 u102 102),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1850,(R Z5710 u32 32),Z1850,Z1850⟩,⟨(R u84 Z2664 84),Z7215,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3708,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1165,(R Z4868 u102 102),Z1165,Z1165⟩,⟨(R u56 Z2052 56),(R Z6198 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2857 56),Z7479,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z455,Z3975,Z455,Z455⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R Z5016 u32 32),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6694,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3076,Z7611,Z3076,Z3076⟩⟩,⟨⟨Z724,(R Z4329 u32 32),Z724,Z724⟩,⟨Z1601,(R Z5454 u32 32),Z1601,Z1601⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z6855 u94 94),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨(R u56 Z3275 56),(R (R Z7736 u92 92) u94 94),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3553,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1076,Z4736,Z1076,Z1076⟩,⟨Z1875,(R Z5756 u32 32),Z1875,Z1875⟩,⟨(R u113 Z2720 113),(R Z7262 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z332,Z3760,Z332,Z332⟩,⟨Z1187,Z4901,Z1187,Z1187⟩,⟨(R u56 Z2068 56),(R Z6414 u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2946,(R Z7503 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4018 u102 102),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1401,Z5048,Z1401,Z1401⟩,⟨(R u107 Z2273 107),Z6758,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 Z3115 45),Z7631,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R u16 (R Z798 u14 14) 16) u32 32),(R Z4382 u32 32),(R (R u16 (R Z798 u14 14) 16) u32 32),(R (R u16 (R Z798 u14 14) 16) u32 32)⟩,⟨(R u127 Z1617 127),(R Z5483 u102 102),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2513 113),Z6879,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3318,(R Z7765 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z174,Z3598,Z174,Z174⟩,⟨Z1108,Z4778,Z1108,Z1108⟩,⟨(R u109 Z1930 109),(R Z5781 u32 32),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2783 u102 102) u120 120),Z7418,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z351,Z3818,Z351,Z351⟩,⟨(R u56 Z1205 56),Z4957,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6474,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2983,Z7562,Z2983,Z2983⟩⟩,⟨⟨(R u107 Z558 107),Z4080,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1469,Z5232,Z1469,Z1469⟩,⟨(R u109 Z2317 109),(R Z6809 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3180,Z7666,Z3180,Z3180⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z4516 u32 32),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1731,(R (R Z5543 u32 32) u102 102),Z1731,Z1731⟩,⟨(R u49 Z2530 49),Z7103,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3357,(R Z7786 u94 94),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39465 ok39465)
