import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s42956 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249034479) (lf 140753327358060) (lf 57349)) (node (lf 1053944578863022218) (lf 123156845822019) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893165191) (lf 1135023665873649748) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 950367285326413872) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490135177) (lf 3424537) (lf 8781532978078582079530) (lf 13490135177)) (node (lf 12416606373) (lf 1008908582051905594) (lf 12416606373) (lf 12416606373)) (node (lf 12322920488879339946054) (lf 9297996782744185028662) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13429788191944845590604) (lf 7010528434717234380808) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3691175955) (lf 3457359) (lf 8707718990081450033212) (lf 3691175955)) (node (lf 16711688377) (lf 94568200912920) (lf 16711688377) (lf 16711688377)) (node (lf 1777863) (lf 8855446063959214129210) (lf 1777863) (lf 1777863)) (node (lf 132507057856689) (lf 855780690384781324) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1351717) (lf 3449251) (lf 1351717) (lf 1351717)) (node (lf 1564859) (lf 9150512885654113337368) (lf 1564859) (lf 1564859)) (node (lf 778319) (lf 8855446078252865290324) (lf 778319) (lf 778319)) (node (lf 2039929) (lf 140751448162318) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597575) (lf 17249050817) (lf 8781451909986754379812) (lf 1597575)) (node (lf 26941189349415) (lf 116559171977262) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035269) (lf 864793387331960878) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129454243913) (lf 140750105501756) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3154239499) (lf 3326251) (lf 7231970450385677025328) (lf 3154239499)) (node (lf 16443220133) (lf 1008913531800387648) (lf 16443220133) (lf 16443220133)) (node (lf 1071970524325265550) (lf 7600977392753112088630) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139104127393965) (lf 936849886690082824) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10330428896601853558792) (lf 3490139) (lf 1153051259596275772) (lf 10330428896601853558792)) (node (lf 67624193450027) (lf 954846689523777560) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120967257) (lf 8855355995265201438784) (lf 8120967257) (lf 8120967257)) (node (lf 8255332403) (lf 1098982770468175884) (lf 8255332403) (lf 8255332403))) (node (node (lf 10847144912193109418018) (lf 107213927677976) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 141300197744801) (lf 112161729380398) (lf 141300197744801) (lf 141300197744801)) (node (lf 843877) (lf 1044951121154342920) (lf 843877) (lf 843877)) (node (lf 9445854497302812360888) (lf 1071947981517602854) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 1153051257985663012) (lf 4630683653)) (node (lf 34637770711055) (lf 900819991971561526) (lf 34637770711055) (lf 34637770711055)) (node (lf 7181295691) (lf 918844280247222318) (lf 7181295691) (lf 7181295691)) (node (lf 16175145189) (lf 828737101985054728) (lf 16175145189) (lf 16175145189))) (node (node (lf 149536802701320) (lf 3277113) (lf 1153049059767681072) (lf 149536802701320)) (node (lf 93696104730989123407855638) (lf 1080973874818842696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 9298167919530025418806) (lf 1728595) (lf 1728595)) (node (lf 110620845065368920025317422) (lf 936856483759947784) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12684894357) (lf 3178857) (lf 1098992671441977412) (lf 12684894357)) (node (lf 173731159187514) (lf 7379535382582227583000) (lf 173731159187514) (lf 173731159187514)) (node (lf 761931) (lf 9298239982621621616704) (lf 761931) (lf 761931)) (node (lf 13724918087124272316500) (lf 6272631653468280750094) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15637880999) (lf 918841536568459288) (lf 15637880999) (lf 15637880999)) (node (lf 1630403) (lf 864793394579767354) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1071972719321268238) (lf 1892515) (lf 1892515)) (node (lf 2056427) (lf 1071953479075741744) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134560903) (lf 3293453) (lf 1153049059096592422) (lf 10134560903)) (node (lf 16174817457) (lf 1116992774085738550) (lf 16174817457) (lf 16174817457)) (node (lf 114912724082885) (lf 1117009263874179118) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 846764700003172360) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235091) (lf 3547567) (lf 8707709980683172020280) (lf 117108257235091)) (node (lf 1515577) (lf 1080977173353726030) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 8855337977568157040698) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792662171752) (lf 882786895388639244) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1319065) (lf 3441009) (lf 1153055660595642472) (lf 1319065)) (node (lf 2072765) (lf 7527172385566955733016) (lf 2072765) (lf 2072765)) (node (lf 6510321741) (lf 9150666034429723279432) (lf 6510321741) (lf 6510321741)) (node (lf 16443547861) (lf 7231952417295469838350) (lf 16443547861) (lf 16443547861))) (node (node (lf 1044936280432230536) (lf 13087637550) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 125907571875973) (lf 927851485944463432) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564549) (lf 950357389318963242) (lf 7852564549) (lf 7852564549)) (node (lf 141304224768189) (lf 114361961283646) (lf 141304224768189) (lf 141304224768189))))) (node (node (node (node (lf 548871) (lf 17248936127) (lf 936839992964333604) (lf 548871)) (node (lf 103915460059301) (lf 136352529481848) (lf 103915460059301) (lf 103915460059301)) (node (lf 40136939708425) (lf 1117024660526923888) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 140749300293680) (lf 16040927463) (lf 16040927463))) (node (node (lf 1812045835) (lf 3195173) (lf 1153049059365027882) (lf 1812045835)) (node (lf 12685041813) (lf 1135014320964337722) (lf 12685041813) (lf 12685041813)) (node (lf 114912858300615) (lf 7822284278442500816950) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127639757) (lf 6789194527430081380360) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1253527) (lf 3424597) (lf 8707746011679214305340) (lf 1253527)) (node (lf 16711622809) (lf 900814493675225112) (lf 16711622809) (lf 16711622809)) (node (lf 2023635) (lf 9298239979323086733370) (lf 2023635) (lf 2023635)) (node (lf 141303419314385) (lf 114361155076108) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1315106069256880132) (lf 3219847) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 35738356260913) (lf 9150539907251877609496) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401457348696) (lf 9150666047623862812768) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 13872496543863466033208) (lf 1062937482922655764) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1335443) (lf 17248952545) (lf 936852087592419364) (lf 1335443)) (node (lf 34637904994343) (lf 131954482479150) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107668971721) (lf 1008908577555300398) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205487820872) (lf 1062965523287736382) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5301985295) (lf 3211569) (lf 7231979457584931782704) (lf 5301985295)) (node (lf 1098981675520901268) (lf 1116998271643877440) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 123709085573321) (lf 9150503894947532996662) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007368015970476) (lf 9002839845076273135624) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10330573028832560971784) (lf 3408225) (lf 1153029269497610302) (lf 10330573028832560971784)) (node (lf 105015911276715) (lf 1134990677302951960) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901657) (lf 8265069192104676802624) (lf 8120901657) (lf 8120901657)) (node (lf 16577880243) (lf 127557308317708) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282290311) (lf 819738699561877528) (lf 12282290311) (lf 12282290311)) (node (lf 106115288670369) (lf 131952938975278) (lf 106115288670369) (lf 106115288670369)) (node (lf 942183) (lf 116009885581324) (lf 942183) (lf 942183)) (node (lf 9445854496202495295672) (lf 846770199171924010) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 1153014974235623462) (lf 13221568645)) (node (lf 91276186993368266130636814) (lf 927848737836482614) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772278987) (lf 1080973869248479278) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803273) (lf 6272532570977943535624) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82814444134824463330082835) (lf 3244349) (lf 1153055656837546032) (lf 82814444134824463330082835)) (node (lf 101717107957927) (lf 927853686511222860) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 7379562422871689527354) (lf 1745107) (lf 1745107)) (node (lf 132507192090831) (lf 1062963870396416008) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14765260948) (lf 3309929) (lf 1153052359644790852) (lf 14765260948)) (node (lf 12953559227) (lf 8264979098121896673304) (lf 12953559227) (lf 12953559227)) (node (lf 1007691) (lf 7822347338732888768584) (lf 1007691) (lf 1007691)) (node (lf 136905641320661) (lf 1153011674090078222) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 15637815461) (lf 1008895936929988632) (lf 15637815461) (lf 15637815461)) (node (lf 42336097181701) (lf 1080966176693944378) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990851) (lf 14161674400) (lf 1990851) (lf 1990851)) (node (lf 2072701) (lf 855781796473192498) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355835527) (lf 3440913) (lf 936845490925207594) (lf 13355835527)) (node (lf 11289668611578869858322) (lf 864793387331960867) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 130306155323589) (lf 1135030259721961518) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 1044923083607834632) (lf 16040943787) (lf 16040943787))) (node (node (lf 1253525) (lf 3293509) (lf 9002866893062316474424) (lf 1253525)) (node (lf 66524816023577) (lf 1080980471888609364) (lf 66524816023577) (lf 66524816023577)) (node (lf 9002984002601856041108) (lf 8265060181606887161914) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107241) (lf 101165807632396) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15101075617) (lf 3539313) (lf 15101075617) (lf 15101075617)) (node (lf 35738356244527) (lf 8855337958876459368472) (lf 35738356244527) (lf 35738356244527)) (node (lf 8389369933) (lf 8265096220299510841420) (lf 8389369933) (lf 8389369933)) (node (lf 8121147495) (lf 8707709957593427836942) (lf 8121147495) (lf 8121147495))) (node (node (lf 10994520702000933650442) (lf 102266124656698) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8412670170696942895236) (lf 1117002670294368328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 950367284923760682) (lf 16443580645) (lf 16443580645)) (node (lf 141304224719069) (lf 1098982773421408318) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1106053) (lf 140754267586798) (lf 936842191987621924) (lf 1106053)) (node (lf 130304812916909) (lf 138551552737404) (lf 130304812916909) (lf 130304812916909)) (node (lf 12101460469257547055112) (lf 864791188308672558) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577847527) (lf 116012436881464) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476787339) (lf 3326245) (lf 936846590839504944) (lf 11476787339)) (node (lf 16443138197) (lf 900827140743299136) (lf 16443138197) (lf 16443138197)) (node (lf 114912858267791) (lf 9298023804341949300790) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823949) (lf 1153018270757289992) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12282159251) (lf 3408215) (lf 1044949475376562236) (lf 12282159251)) (node (lf 34638710399003) (lf 1080958478770372632) (lf 34638710399003) (lf 34638710399003)) (node (lf 2023575) (lf 7822320312737077985344) (lf 2023575) (lf 2023575)) (node (lf 9445818464107210014928) (lf 140749836845068) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1351813) (lf 3441021) (lf 1351813) (lf 1351813)) (node (lf 11806208975238779568176) (lf 9298167903037351002136) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709622460577) (lf 14161674335) (lf 123709622460577) (lf 123709622460577)) (node (lf 141303956300009) (lf 1153024868632461332) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 872488965) (lf 141304224751841) (lf 1153025969217847332) (lf 872488965)) (node (lf 61027123601455) (lf 837769590141796387) (lf 61027123601455) (lf 61027123601455)) (node (lf 7969930299079227113608) (lf 900825483422728238) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803303) (lf 140751649931332) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113259295359110) (lf 3227955) (lf 936856486444302384) (lf 113259295359110)) (node (lf 34638441930803) (lf 1135012670153392192) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178579145) (lf 9150512902146787754038) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856929871) (lf 8707709954294892953608) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 6789122479188201341064) (lf 3514795) (lf 1098992671039324222) (lf 6789122479188201341064)) (node (lf 1126004373065261234) (lf 7527091320773662916632) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564368537) (lf 8265096213702441074752) (lf 14564368537) (lf 14564368537)) (node (lf 68727597867123) (lf 140753058463756) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11879637157) (lf 837753098071392280) (lf 11879637157) (lf 11879637157)) (node (lf 9445602264933595545776) (lf 864791195556511798) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892581) (lf 129756532932620) (lf 1892581) (lf 1892581)) (node (lf 8389615675) (lf 1098971778305130538) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 882795696851320965) (lf 3350935) (lf 7010591501604692099110) (lf 882795696851320965)) (node (lf 1450033) (lf 1008906383028650038) (lf 1450033) (lf 1450033)) (node (lf 59928551710789) (lf 1008918473160097838) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063176) (lf 936826796945555464) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 945853788350218387) (lf 3162431) (lf 1153029268692303922) (lf 945853788350218387)) (node (lf 100617327796375) (lf 1008918479804039244) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 8265006138411358617658) (lf 1744981) (lf 1744981)) (node (lf 16040943823) (lf 1153049057083326472) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805764239) (lf 3244397) (lf 140753059315816) (lf 10805764239)) (node (lf 16980091067) (lf 7379562404179991855128) (lf 16980091067) (lf 16980091067)) (node (lf 1810635) (lf 9298086864632337252424) (lf 1810635) (lf 1810635)) (node (lf 139104933028069) (lf 7231916388498450808846) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12416589961) (lf 1080971123154092056) (lf 12416589961) (lf 12416589961)) (node (lf 46734412128261) (lf 918839888643194944) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 950356289404665892) (lf 1876069) (lf 1876069)) (node (lf 68726792364093) (lf 114361558630456) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1122313) (lf 3424531) (lf 7010591503803715354666) (lf 1122313)) (node (lf 12550856883) (lf 900822190994817082) (lf 12550856883) (lf 12550856883)) (node (lf 990906280989769924) (lf 7084387493895012302902) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727060930667) (lf 6789140484234552836104) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1220741) (lf 3375433) (lf 1062963873617641528) (lf 1220741)) (node (lf 1405189058732695576) (lf 1080987068958376032) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 729111) (lf 8265069188806141919290) (lf 729111) (lf 729111)) (node (lf 141303419363561) (lf 882795691481792524) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 303139) (lf 3228021) (lf 303139) (lf 303139)) (node (lf 1432179320012849198) (lf 7822338305145354944536) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1843421) (lf 8855446073854818779212) (lf 1843421) (lf 1843421)) (node (lf 2040055) (lf 8707718964792682594318) (lf 2040055) (lf 2040055))) (node (node (lf 102815948431499) (lf 107215270019136) (lf 102815948431499) (lf 102815948431499)) (node (lf 4899528711) (lf 1117004869317623884) (lf 4899528711) (lf 4899528711)) (node (lf 15906676901) (lf 1071972721200316458) (lf 15906676901) (lf 15906676901)) (node (lf 139104664527037) (lf 140750643003460) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1597573) (lf 137455464202430) (lf 6936768495413189017636) (lf 1597573)) (node (lf 1062946280693907620) (lf 107215269134382) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 110514274869385) (lf 1008906378532012078) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 140749837164600) (lf 15503777959) (lf 15503777959))) (node (node (lf 5167489035) (lf 3326247) (lf 936849889374437424) (lf 5167489035)) (node (lf 12416491669) (lf 918841539252813888) (lf 12416491669) (lf 12416491669)) (node (lf 1071971074416656582) (lf 8265042165009354391606) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507057627309) (lf 1153019370268934152) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1253401) (lf 3359067) (lf 9003056046445689634876) (lf 1253401)) (node (lf 67624059232307) (lf 837753097467314200) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973385289) (lf 9298059838636526469184) (lf 5973385289) (lf 5973385289)) (node (lf 9445818464106941382832) (lf 114361960480780) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1368103) (lf 3383707) (lf 1368103) (lf 1368103)) (node (lf 1441187618913452080) (lf 100067101294638) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1013430876934635680) (lf 828737104602660872) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 141303956185305) (lf 140748495519780) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1409392645) (lf 9482761497348356702400) (lf 1062963872275464228) (lf 1409392645)) (node (lf 61026049810471) (lf 864791188308672547) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443753096) (lf 1008911876090232878) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712016103) (lf 17181573215) (lf 16712016103) (lf 16712016103))) (node (node (lf 3288440841) (lf 3408183) (lf 1062963873080770608) (lf 3288440841)) (node (lf 65424767508519) (lf 927851485340483656) (lf 65424767508519) (lf 65424767508519)) (node (lf 1080978823360118984) (lf 9150539923744552026166) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 61030076637231) (lf 8560145008904202862600) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 7969822190145161576584) (lf 3228003) (lf 1153052359242137662) (lf 7969822190145161576584)) (node (lf 1548349) (lf 8855256894083166552088) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 8855446067257749012544) (lf 16711885001) (lf 16711885001)) (node (lf 68727597867093) (lf 792721504877281294) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416589991) (lf 864774695835664408) (lf 12416589991) (lf 12416589991)) (node (lf 565315) (lf 1008906383632629814) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 828740403137544206) (lf 1876131) (lf 1876131)) (node (lf 16980599027) (lf 855780696961564720) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2617368583) (lf 3211529) (lf 1153025969352065062) (lf 2617368583)) (node (lf 7583834161) (lf 1080963977066709046) (lf 7583834161) (lf 7583834161)) (node (lf 59928551661581) (lf 1008919572671741998) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 738678308946083848) (lf 7449960491) (lf 7449960491))) (node (node (lf 1243006692703223812) (lf 3440961) (lf 1153052358436831282) (lf 1243006692703223812)) (node (lf 9076653869361651925142) (lf 954876381639639118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 7527172404258653405242) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946281) (lf 87970459795468) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10738647182) (lf 3285391) (lf 1099009164921700462) (lf 10738647182)) (node (lf 12953559213) (lf 8265006119719660945432) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 9298113886230101524552) (lf 2056395) (lf 2056395)) (node (lf 16712114389) (lf 936846588557803534) (lf 16712114389) (lf 16712114389))) (node (node (lf 828759099600830600) (lf 1116999920173121560) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117111747322053) (lf 1080969475228827712) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 140751649669156) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050138345532) (lf 855787294031331388) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 9740205143286557491204) (lf 3293461) (lf 1153022671085568042) (lf 9740205143286557491204)) (node (lf 16308986035) (lf 918841538850160698) (lf 16308986035) (lf 16308986035)) (node (lf 1062970472298815684) (lf 7822257256844736544822) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68727060930637) (lf 6789149491433807593480) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1237015) (lf 3490121) (lf 1153052358839484472) (lf 1237015)) (node (lf 12416639129) (lf 1117024662070427760) (lf 12416639129) (lf 12416639129)) (node (lf 581655) (lf 8265096210403906191418) (lf 581655) (lf 581655)) (node (lf 141303419363505) (lf 114360618139660) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1351843) (lf 3252619) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 9298077831044803428376) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 9298113889528636407886) (lf 16980353229) (lf 16980353229)) (node (lf 16577880247) (lf 1153029266276384782) (lf 16577880247) (lf 16577880247))) (node (node (lf 837764100167843978) (lf 116559776604244) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893181639) (lf 1135020367338766414) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 140748897640490) (lf 1892455) (lf 1892455)) (node (lf 9445872513899808129212) (lf 134154378543220) (lf 9445872513899808129212) (lf 9445872513899808129212)))))) (node (node (node (node (node (lf 155653) (lf 17249034431) (lf 140753461575790) (lf 155653)) (node (lf 97318390292645) (lf 123158389948512) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486430125394151096454) (lf 1080987067414872160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 116012436815920) (lf 7449927719) (lf 7449927719))) (node (node (lf 900803497552822404) (lf 3490073) (lf 1153029268155433002) (lf 900803497552822404)) (node (lf 12416606357) (lf 1008913531397734458) (lf 12416606357) (lf 12416606357)) (node (lf 12322848423038629232654) (lf 7379562420672666271798) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13429788193594314358860) (lf 936842190108573704) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 3691175943) (lf 3490127) (lf 8781505966376422457404) (lf 3691175943)) (node (lf 1515673) (lf 819749700382408728) (lf 1515673) (lf 1515673)) (node (lf 2023641) (lf 9150593969139103825978) (lf 2023641) (lf 2023641)) (node (lf 141303419347153) (lf 114361020841996) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 160531180961796) (lf 3506553) (lf 160531180961796) (lf 160531180961796)) (node (lf 1564855) (lf 9298086838244058185752) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 9150593983432754987092) (lf 1843297) (lf 1843297)) (node (lf 66528306077753) (lf 1153049057485979662) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1204363) (lf 17249018097) (lf 1153019372147982372) (lf 1204363)) (node (lf 34637904994347) (lf 116561319460910) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912455598217) (lf 900822184887795758) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642341) (lf 140751649865788) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5301723147) (lf 3359023) (lf 936852088397725744) (lf 5301723147)) (node (lf 16443023509) (lf 1080969474624847936) (lf 16443023509) (lf 16443023509)) (node (lf 114912858317001) (lf 7822338321638029361206) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007368016167116) (lf 8560117987306438590472) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10330573011789929414664) (lf 3539291) (lf 1153052359107919932) (lf 10330573011789929414664)) (node (lf 94905178124558541550665754) (lf 1008889885857529880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288921) (lf 9150503900445091135552) (lf 6510288921) (lf 6510288921)) (node (lf 111830139851395719213236274) (lf 140750239547404) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10847144907794593103878) (lf 107212584632344) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197728441) (lf 113261241024558) (lf 141300197728441) (lf 141300197728441)) (node (lf 876645) (lf 1062965519663857672) (lf 876645) (lf 876645)) (node (lf 9445854497302812229816) (lf 1098969579281874982) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 4630814725) (lf 3227907) (lf 1153052357497307172) (lf 4630814725)) (node (lf 61027123585063) (lf 900827140072210486) (lf 61027123585063) (lf 61027123585063)) (node (lf 13893214411) (lf 927851479636181038) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 114358336192520) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1204243) (lf 3359035) (lf 9003074054247129382960) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 1117002671837872200) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 696403) (lf 9150666024534118629430) (lf 696403) (lf 696403)) (node (lf 13503521126143666798638) (lf 8560172030501967134728) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14832378005) (lf 3211625) (lf 140751448604740) (lf 14832378005)) (node (lf 173731159212093) (lf 7527109335172172431384) (lf 173731159212093) (lf 173731159212093)) (node (lf 1007709) (lf 9298276011418640646208) (lf 1007709) (lf 1007709)) (node (lf 13724936101522781798484) (lf 6789140487533087719438) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15637733513) (lf 927848735823216664) (lf 15637733513) (lf 15637733513)) (node (lf 1663171) (lf 900822191598796858) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 140751649488910) (lf 1990891) (lf 1990891)) (node (lf 2056379) (lf 1098975076840013872) (lf 2056379) (lf 2056379)))) (node (node (node (lf 11208302727) (lf 3326221) (lf 1153052357631524902) (lf 11208302727)) (node (lf 131954281685164) (lf 1116992771199623222) (lf 131954281685164) (lf 131954281685164)) (node (lf 130306155323595) (lf 1135023662652096558) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 855771899257929736) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220755) (lf 3178821) (lf 8781496956978144444472) (lf 1220755)) (node (lf 35737953558553) (lf 1117005970372755534) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406084) (lf 9150485882748046737466) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792662171696) (lf 90170691190796) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1581217) (lf 3457393) (lf 1153052362329145452) (lf 1581217)) (node (lf 16980091053) (lf 7600959361861928157208) (lf 16980091053) (lf 16980091053)) (node (lf 8389402717) (lf 9298239987019668127816) (lf 8389402717) (lf 8389402717)) (node (lf 9298276040563618513108) (lf 936849887092736014) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1044936280432214152) (lf 107214598930486) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8412670172896167502018) (lf 954873083708735560) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 950360687853895722) (lf 7852564517) (lf 7852564517)) (node (lf 139105067245805) (lf 1044939577892864062) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 155659) (lf 16846348479) (lf 1153012775078117412) (lf 155659)) (node (lf 130303739125925) (lf 138550008840227) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 1135039059036438640) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 116012436832306) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 3227941) (lf 1153051258388316202) (lf 2885787659)) (node (lf 16443220147) (lf 900825483422728227) (lf 16443220147) (lf 16443220147)) (node (lf 131405666967755) (lf 8265006136212335362102) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127639725) (lf 7010555456314998652936) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268893319) (lf 3473749) (lf 8781532987974186729532) (lf 10268893319)) (node (lf 1531963) (lf 918828892184739864) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 9298276008120105762874) (lf 1728663) (lf 1728663)) (node (lf 141303419314353) (lf 1071954575231434764) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1315106069256880132) (lf 3375485) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 35738356228145) (lf 9298113859841822457880) (lf 35738356228145) (lf 35738356228145)) (node (lf 193520556818524) (lf 9298240000213807661152) (lf 193520556818524) (lf 193520556818524)) (node (lf 13872496543862660726840) (lf 7231862348601457147924) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1597587) (lf 17248952513) (lf 8707709969688055742500) (lf 1597587)) (node (lf 26941189316623) (lf 136352529055790) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311039013001) (lf 1080966172666970158) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196226605860044900) (lf 140751649882174) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9961593105863866925062) (lf 3244337) (lf 936853187909369904) (lf 9961593105863866925062)) (node (lf 1098981675118133396) (lf 1116998268757762112) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 132505178595529) (lf 9298077847537477845046) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298226494919463764140) (lf 1153022668803866632) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715094462613) (lf 3440993) (lf 1044949475510779966) (lf 101715094462613)) (node (lf 138001528610987) (lf 6863008534118911098904) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272277) (lf 8855365002464456196160) (lf 15101272277) (lf 15101272277)) (node (lf 16846315699) (lf 129756331606028) (lf 16846315699) (lf 16846315699))) (node (node (lf 15503646887) (lf 878301993096364056) (lf 15503646887) (lf 15503646887)) (node (lf 141300197695665) (lf 136350985551918) (lf 141300197695665) (lf 141300197695665)) (node (lf 942187) (lf 116010288283660) (lf 942187) (lf 942187)) (node (lf 2056315) (lf 855777398426681386) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074183301) (lf 3293443) (lf 936845490656772134) (lf 11074183301)) (node (lf 91277957943850287122169894) (lf 954863187500105782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893197963) (lf 1117002666804314158) (lf 13893197963) (lf 13893197963)) (node (lf 16712081641) (lf 6493893499862860808200) (lf 16712081641) (lf 16712081641))) (node (node (lf 10134659219) (lf 3277117) (lf 1153024870645727282) (lf 10134659219)) (node (lf 135802102669491) (lf 954875282128011340) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728707) (lf 7527136375461634375738) (lf 1728707) (lf 1728707)) (node (lf 16175194343) (lf 1071971069651173384) (lf 16175194343) (lf 16175194343))) (node (node (lf 120958896832660) (lf 3342697) (lf 1153055658179723332) (lf 120958896832660)) (node (lf 139101174472891) (lf 8855274908481676066840) (lf 139101174472891) (lf 139101174472891)) (node (lf 614427) (lf 8265069196502723313736) (lf 614427) (lf 614427)) (node (lf 16712114419) (lf 936839991487938574) (lf 16712114419) (lf 16712114419))) (node (node (lf 12416491657) (lf 1008889885857701912) (lf 12416491657) (lf 12416491657)) (node (lf 55531042054213) (lf 1116994973712973882) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990819) (lf 17181179987) (lf 1990819) (lf 1990819)) (node (lf 68727732019261) (lf 114361155977266) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 11208417415) (lf 3457297) (lf 1153018273038991402) (lf 11208417415)) (node (lf 11289920815357227327522) (lf 864793393975787578) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 130306960662733) (lf 1117024657037197358) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846250155) (lf 1071944681372106760) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295441557) (lf 3342661) (lf 1153025970560024632) (lf 14295441557)) (node (lf 1405158271937331224) (lf 1117009268907638868) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9003002017000365523092) (lf 8855355991966666555450) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363565) (lf 13959954444) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12953329817) (lf 3359091) (lf 12953329817) (lf 12953329817)) (node (lf 35738356211759) (lf 9150485864056349065240) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 8855392030659290234956) (lf 15101305045) (lf 15101305045)) (node (lf 8121147447) (lf 1153024868229808142) (lf 8121147447) (lf 8121147447))) (node (node (lf 10994736881380318601250) (lf 107214867365946) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8412670172895966150788) (lf 1135017068803883080) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 116012436766762) (lf 15638241477) (lf 15638241477)) (node (lf 141304224719037) (lf 140750240350270) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1138821) (lf 140754267586750) (lf 8781415881189735350308) (lf 1138821)) (node (lf 130304812884133) (lf 107214597963822) (lf 130304812884133) (lf 130304812884133)) (node (lf 12101532535098123534344) (lf 900819985864507438) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040911047) (lf 1062965522885083192) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 3162407) (lf 1153019372953288752) (lf 13624270987)) (node (lf 12685090981) (lf 918839882200645667) (lf 12685090981) (lf 12685090981)) (node (lf 131405666967695) (lf 7527172402059630149686) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 6789203534629336137736) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237127) (lf 3424599) (lf 1062963873886076988) (lf 1237127)) (node (lf 67624193466427) (lf 1116987275789402136) (lf 67624193466427) (lf 67624193466427)) (node (lf 1108004269683425430) (lf 8265042170506912530496) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 9445818464107210014896) (lf 114361826246668) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1876133) (lf 3473789) (lf 1876133) (lf 1876133)) (node (lf 1441187619047702584) (lf 9150666008041444212760) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345441441) (lf 950352988990685192) (lf 141302345441441) (lf 141302345441441)) (node (lf 141303956283625) (lf 1153049057888632852) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1409359877) (lf 141304224686305) (lf 936856485638996004) (lf 1409359877)) (node (lf 61026184060943) (lf 837769597188259894) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560226109437932765320) (lf 918839882200645678) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404873) (lf 129756533751916) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1006739465) (lf 3277107) (lf 9002893910262034235440) (lf 1006739465)) (node (lf 31339772796967) (lf 1135012667535679552) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353741) (lf 9298086854736732602422) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856929839) (lf 8781496930589865377800) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7969714099905612644488) (lf 3539297) (lf 140751448555582) (lf 7969714099905612644488)) (node (lf 1126004373065261226) (lf 7600878297068635340824) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 15101272265) (lf 8855392024062220468288) (lf 15101272265) (lf 15101272265)) (node (lf 66528306159701) (lf 140753326931980) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12416508069) (lf 878304192119652376) (lf 12416508069) (lf 12416508069)) (node (lf 9445602264933595545760) (lf 900819992575541302) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925349) (lf 130856044576780) (lf 1925349) (lf 1925349)) (node (lf 8255332411) (lf 140748898172970) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1105927) (lf 3514795) (lf 936852087726637094) (lf 1105927)) (node (lf 4362477615) (lf 1008906378532118582) (lf 4362477615) (lf 4362477615)) (node (lf 42336231399437) (lf 1080976068271767598) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 1152999579059339272) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3350935) (lf 140751448457266) (lf 1220629)) (node (lf 135801968418983) (lf 1080976073842098252) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672045589) (lf 8855301948771138011194) (lf 64327672045589) (lf 64327672045589)) (node (lf 16040911055) (lf 1153051256106614792) (lf 16040911055) (lf 16040911055))) (node (node (lf 12819112087) (lf 3309933) (lf 1071986467645800556) (lf 12819112087)) (node (lf 12685107373) (lf 7527136356769936703512) (lf 12685107373) (lf 12685107373)) (node (lf 2056413) (lf 8265096218100487585864) (lf 2056413) (lf 2056413)) (node (lf 139104933028053) (lf 936845489046159374) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15637881009) (lf 1116976278524944408) (lf 15637881009) (lf 15637881009)) (node (lf 97926681079912863791333380) (lf 927847087897952320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 116012436717604) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050675347548) (lf 1062950677867495480) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1677795335) (lf 3178773) (lf 7231952432688632627242) (lf 1677795335)) (node (lf 12282388627) (lf 900827140340645946) (lf 12282388627) (lf 12282388627)) (node (lf 1062963875027697860) (lf 7379535399074901999670) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129722712141) (lf 936838891573641224) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14295408773) (lf 3408201) (lf 140751448506424) (lf 14295408773)) (node (lf 1515703) (lf 1117015863829921888) (lf 1515703) (lf 1515703)) (node (lf 680007) (lf 8855364999165921312826) (lf 680007) (lf 680007)) (node (lf 132507192074449) (lf 140748494503948) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 319523) (lf 3277173) (lf 319523) (lf 319523)) (node (lf 106115691405495) (lf 8265060162915189489688) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832804045) (lf 9150593979034708475980) (lf 14832804045) (lf 14832804045)) (node (lf 16712130791) (lf 8781505941087655018510) (lf 16712130791) (lf 16712130791))) (node (node (lf 129205167038635) (lf 112161729380387) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302181895) (lf 1135019267827138636) (lf 5302181895) (lf 5302181895)) (node (lf 16443547845) (lf 1098994318964588586) (lf 16443547845) (lf 16443547845)) (node (lf 9445872513900345131228) (lf 127557308776552) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1138823) (lf 17249050873) (lf 7010555471708161441828) (lf 1138823)) (node (lf 1062952877965025450) (lf 109964249595950) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 128107132035271) (lf 1080963973643681838) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 950363987596787772) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5167489029) (lf 3162411) (lf 8707691961886615994416) (lf 5167489029)) (node (lf 16443187365) (lf 927848738507571264) (lf 16443187365) (lf 16443187365)) (node (lf 936862535504150670) (lf 8855337975369133785142) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104127590605) (lf 6936804508817045258248) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 31337759301653) (lf 3391835) (lf 1153049060572987452) (lf 31337759301653)) (node (lf 33539064422427) (lf 864774695634190360) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901717) (lf 7600977398250670227520) (lf 8120901717) (lf 8120901717)) (node (lf 9445818463007429755056) (lf 1044939574134423564) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 30239724199943) (lf 107215269134371) (lf 30239724199943) (lf 30239724199943)) (node (lf 106115691421873) (lf 102266124582958) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214430691488) (lf 114358336774152) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 141303956185273) (lf 765703206855852070) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 2483134469) (lf 3162371) (lf 1071971071530221604) (lf 2483134469)) (node (lf 34637770743823) (lf 864791194952532022) (lf 34637770743823) (lf 34637770743823)) (node (lf 1663051) (lf 1080969471201902638) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 140753327775852) (lf 15638257865) (lf 15638257865))) (node (node (lf 149534520999944) (lf 3424567) (lf 1071971072335527984) (lf 149534520999944)) (node (lf 34638307680295) (lf 954873085252239432) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080987069898670284) (lf 9298113876334496874550) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 61029808201775) (lf 8707718961494147710984) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 7969822190145161560200) (lf 3260771) (lf 1153055657777070142) (lf 7969822190145161560200)) (node (lf 68723839311931) (lf 9150404799263056248856) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564270233) (lf 9150593972437638709312) (lf 14564270233) (lf 14564270233)) (node (lf 66528306045013) (lf 114359947870222) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11879637129) (lf 878307490654584856) (lf 11879637129) (lf 11879637129)) (node (lf 581699) (lf 1080963977670688822) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 116012436537358) (lf 1925351) (lf 1925351)) (node (lf 16980599019) (lf 114361021759536) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2617434119) (lf 3293449) (lf 936856485773213734) (lf 2617434119)) (node (lf 1369155863667154990) (lf 1080963973643788342) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 59929625468941) (lf 1080977167783411758) (lf 59929625468941) (lf 59929625468941)) (node (lf 7181262891) (lf 747685508200841224) (lf 7181262891) (lf 7181262891))) (node (node (lf 1243039678052057092) (lf 3473729) (lf 7010609525898806263864) (lf 1243039678052057092)) (node (lf 9076626847213796245654) (lf 954876383787122766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 7600959380553625829434) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 114358738862092) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12751995030) (lf 3342703) (lf 140753461969006) (lf 12751995030)) (node (lf 16980123837) (lf 8855301930079440338968) (lf 16980123837) (lf 16980123837)) (node (lf 137453719142602) (lf 8855446071655795523656) (lf 137453719142602) (lf 137453719142602)) (node (lf 139104664461525) (lf 8781451897892126474254) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1044936280432230564) (lf 1134996726496591896) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125907840344261) (lf 1116998272247857216) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 950352991003951142) (lf 7852630117) (lf 7852630117)) (node (lf 14020088509751603462204) (lf 114361827065916) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 10268778631) (lf 3277079) (lf 1153024870108856362) (lf 10268778631)) (node (lf 133603213631667) (lf 927848738104918074) (lf 133603213631667) (lf 133603213631667)) (node (lf 1695823) (lf 8264979114614571089974) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630988) (lf 936839991085285384) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1677910035) (lf 3391821) (lf 1153055657374416952) (lf 1677910035)) (node (lf 16711622839) (lf 1135039060579942512) (lf 16711622839) (lf 16711622839)) (node (lf 974871) (lf 8855392020763685584954) (lf 974871) (lf 974871)) (node (lf 132507191877809) (lf 140748897206284) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1368227) (lf 3375481) (lf 1368227) (lf 1368227)) (node (lf 1581247) (lf 7822347312344609701912) (lf 1581247) (lf 1581247)) (node (lf 1810637) (lf 8855446074954330406990) (lf 1810637) (lf 1810637)) (node (lf 2023655) (lf 1044949472289554446) (lf 2023655) (lf 2023655))) (node (node (lf 1053944578930204834) (lf 116561320181844) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15503794375) (lf 1008922876307046484) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 950360688256548912) (lf 7449944167) (lf 7449944167)) (node (lf 9335178535360133824700) (lf 17181573280) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 90119) (lf 17249001711) (lf 140753864228980) (lf 90119)) (node (lf 103915728511147) (lf 131952938975299) (lf 103915728511147) (lf 103915728511147)) (node (lf 1646665) (lf 1117015864433901664) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 140749300195376) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 3522841) (lf 1044949474168602666) (lf 1138699)) (node (lf 16443187379) (lf 1080971125435793466) (lf 16443187379) (lf 16443187379)) (node (lf 12322920488879339945998) (lf 7527136373262611120182) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091627) (lf 8781415865796572561416) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10256632912558071889926) (lf 3375445) (lf 1153025970828460092) (lf 10256632912558071889926)) (node (lf 2039993) (lf 837764098891923480) (lf 2039993) (lf 2039993)) (node (lf 1777815) (lf 9298167921729048674362) (lf 1777815) (lf 1777815)) (node (lf 141303419347121) (lf 140749299908620) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 160535408844834) (lf 3539321) (lf 160535408844834) (lf 160535408844834)) (node (lf 1581121) (lf 8265096191712208519192) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 9298167936022699835476) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 13872496543863466164312) (lf 1153051256509267982) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1335435) (lf 17249018081) (lf 7010591500505180471332) (lf 1335435)) (node (lf 26941189349391) (lf 123156241842222) (lf 26941189349391) (lf 26941189349391)) (node (lf 119310502109321) (lf 918836583665713198) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454227529) (lf 140750105600060) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3154239495) (lf 3522863) (lf 8707709976285125509168) (lf 3154239495)) (node (lf 846777896962130068) (lf 1080971125838446656) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 123709085573325) (lf 8265060179407863906358) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007368016167084) (lf 8707691939896383438856) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10330573028832560988180) (lf 3318163) (lf 1153055657642852412) (lf 10330573028832560988180)) (node (lf 105016045559979) (lf 1080947480969199640) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120901705) (lf 9298077853035035983936) (lf 8120901705) (lf 8120901705)) (node (lf 16846332147) (lf 114362363183116) (lf 16846332147) (lf 16846332147))) (node (node (lf 10847144912192639614982) (lf 819738698689306648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115557105825) (lf 116559775957038) (lf 106115557105825) (lf 106115557105825)) (node (lf 942181) (lf 1071972718918615048) (lf 942181) (lf 942181)) (node (lf 9187586568371679461560) (lf 792727003643379754) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 1153055656032239652) (lf 10000343173)) (node (lf 61026049777679) (lf 918834390481076278) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 954873077803057198) (lf 15772262603) (lf 15772262603)) (node (lf 16712016101) (lf 140746615259144) (lf 16712016101) (lf 16712016101))) (node (node (lf 3422724115) (lf 3178813) (lf 1153051258790969392) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 1135017068199903304) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942163) (lf 9298239977124063477814) (lf 942163) (lf 942163)) (node (lf 13503521126143398363182) (lf 1153029265873731592) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14832607393) (lf 3228009) (lf 1153049061109858372) (lf 14832607393)) (node (lf 12953559227) (lf 7600896311467144855576) (lf 12953559227) (lf 12953559227)) (node (lf 778315) (lf 7822338331533634011208) (lf 778315) (lf 778315)) (node (lf 13724936103172250566740) (lf 6936714440123032567822) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12416589989) (lf 954852741401444376) (lf 12416589989) (lf 12416589989)) (node (lf 1613893) (lf 954865387127341114) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 950352989795991572) (lf 1925315) (lf 1925315)) (node (lf 16846315707) (lf 140749300826160) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13355786375) (lf 3162383) (lf 6789194546121779052586) (lf 13355786375)) (node (lf 1466419) (lf 1116999922186387510) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 1080987063388209198) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 882793497022201864) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295408787) (lf 3195205) (lf 1153024871048380472) (lf 14295408787)) (node (lf 66524816023607) (lf 1135020368882270286) (lf 66524816023607) (lf 66524816023607)) (node (lf 8117540287063797563540) (lf 9298059835337991585850) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1657386792662138928) (lf 91270202834956) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1843361) (lf 3482023) (lf 1153055660864077932) (lf 1843361)) (node (lf 1564735) (lf 7822320290746845429784) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 9298276015816687157320) (lf 6241820749) (lf 6241820749)) (node (lf 2023543) (lf 9002839848374808018958) (lf 2023543) (lf 2023543))) (node (node (lf 1400875) (lf 102266124582947) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 1008916279237279816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 950362886877184042) (lf 6778560549) (lf 6778560549)) (node (lf 139105067245757) (lf 1062953976402378814) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 548875) (lf 16846282943) (lf 6789167521225479897124) (lf 548875)) (node (lf 103915728511141) (lf 138550009159804) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259970569) (lf 1135043457082949752) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 140751649783858) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033271307) (lf 3260709) (lf 1153055656434892842) (lf 5033271307)) (node (lf 12013838485) (lf 900825489529700416) (lf 12013838485) (lf 12013838485)) (node (lf 114912858300559) (lf 8855301946572114755638) (lf 114912858300559) (lf 114912858300559)) (node (lf 130307900154029) (lf 936845488643506184) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12282175639) (lf 3490133) (lf 9002893916859104002108) (lf 12282175639)) (node (lf 34638710399027) (lf 954857689203769368) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023623) (lf 7527172407557188288576) (lf 2023623) (lf 2023623)) (node (lf 132506789224625) (lf 140749434142732) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1417381) (lf 3391869) (lf 1417381) (lf 1417381)) (node (lf 35738222010417) (lf 8855446045267516456984) (lf 35738222010417) (lf 35738222010417)) (node (lf 193520556818520) (lf 9298276029010826690656) (lf 193520556818520) (lf 193520556818520)) (node (lf 13872496542763149099064) (lf 7010555462912068419604) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 7158066364012550996100) (lf 17248821441) (lf 8781496945983028166692) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 138549404860462) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035209) (lf 1116994970222805038) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282160193960349040712) (lf 116012436979780) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13892706443) (lf 3162419) (lf 8707718983484380266544) (lf 13892706443)) (node (lf 1098981675520786580) (lf 1116999922857476160) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 132506252353743) (lf 8265069186607118663734) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298240007367613317292) (lf 7010609499510527197192) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88520954912905) (lf 3473761) (lf 1062963874020294718) (lf 88520954912905)) (node (lf 138001260109995) (lf 7084369463003828371480) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 9150512907644345892928) (lf 14564368585) (lf 14564368585)) (node (lf 9224480056519836713138) (lf 130855843250188) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 127005875298439) (lf 837753097467224088) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197630113) (lf 138550008840238) (lf 141300197630113) (lf 141300197630113)) (node (lf 942147) (lf 14161674252) (lf 942147) (lf 942147)) (node (lf 8389615731) (lf 114360619106346) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 1153018272770555942) (lf 13221666949)) (node (lf 91277957943850287122169870) (lf 954870335600754742) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8634004080183119200394) (lf 1135017065582231598) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145161) (lf 6789041405042750504968) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013707411) (lf 3309885) (lf 1153025970157371442) (lf 12013707411)) (node (lf 105015642841255) (lf 954875284275494988) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990867) (lf 7600923351756606799930) (lf 1990867) (lf 1990867)) (node (lf 132507192058063) (lf 1098992667415445512) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14765490336) (lf 3178861) (lf 1062977069367787624) (lf 14765490336)) (node (lf 12685107373) (lf 9150422813661565763608) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608356753915930) (lf 8855365006862502707272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664576213) (lf 6789167509130851991566) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15637880997) (lf 1008913529116033048) (lf 15637880997) (lf 15637880997)) (node (lf 46734143692805) (lf 1135009372222488634) (lf 46734143692805) (lf 46734143692805)) (node (lf 1597603) (lf 17181179999) (lf 1597603) (lf 1597603)) (node (lf 68727329366077) (lf 855785095008075832) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13356032135) (lf 3490065) (lf 8560090984400371990570) (lf 13356032135)) (node (lf 11289920813158002606098) (lf 864793387533336634) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 130306960629957) (lf 1135039055815114798) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 140748226887688) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235077) (lf 3162439) (lf 936856486981173304) (lf 117108257235077)) (node (lf 1405189058732695606) (lf 1135023667417153620) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 729159) (lf 9298077849736501100602) (lf 729159) (lf 729159)) (node (lf 132507192107217) (lf 130852622024716) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15100813465) (lf 3178869) (lf 15100813465) (lf 15100813465)) (node (lf 34638576148527) (lf 9298059816646293913624) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 9150539935839179931724) (lf 15101305037) (lf 15101305037)) (node (lf 7986798647) (lf 936853185627668494) (lf 7986798647) (lf 7986798647))) (node (node (lf 10994736874783047434250) (lf 105564659515427) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1630279) (lf 954875282731991116) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1044951123436044330) (lf 16443613413) (lf 16443613413)) (node (lf 141304224653533) (lf 114362363936836) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1204357) (lf 140754267521214) (lf 1153014974101405732) (lf 1204357)) (node (lf 846773498580123812) (lf 102265520603182) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12101532535098123517960) (lf 918834384642424878) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040911015) (lf 140749837066296) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3211559) (lf 6936804530807277813808) (lf 13624500363)) (node (lf 12685090965) (lf 918839888039215168) (lf 12685090965) (lf 12685090965)) (node (lf 131405532717199) (lf 7600959378354602573878) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091597) (lf 936846588155150344) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1499287) (lf 3473751) (lf 140751448539196) (lf 1499287)) (node (lf 33539064487979) (lf 1135001674298916888) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777753) (lf 8855337980866691924032) (lf 1777753) (lf 1777753)) (node (lf 8892402629997261095088) (lf 1062952873400696844) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11611185285) (lf 3506557) (lf 11611185285) (lf 11611185285)) (node (lf 1441187619047702576) (lf 9298239960631389061144) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345375905) (lf 828737103797354504) (lf 141302345375905) (lf 141302345375905)) (node (lf 141303956283609) (lf 792723705108496420) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 2483101701) (lf 141303956250849) (lf 1153029267752779812) (lf 2483101701)) (node (lf 34637770743847) (lf 837769590745808950) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262138234951729288) (lf 927847081589604398) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145191) (lf 17181573203) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288457229) (lf 3326259) (lf 1153029268558086192) (lf 3288457229)) (node (lf 65424767508531) (lf 1135014321366990912) (lf 65424767508531) (lf 65424767508531)) (node (lf 132506252353737) (lf 8265096208204882935862) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856897071) (lf 1153024867827154952) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7969822190145161576596) (lf 3162467) (lf 1153049060707205182) (lf 7969822190145161576596)) (node (lf 1126003273486450858) (lf 7822239225953552613400) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16711950553) (lf 9150539929242110165056) (lf 16711950553) (lf 16711950553)) (node (lf 68727329415253) (lf 140753461166092) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11208532105) (lf 864774695634100248) (lf 11208532105) (lf 11208532105)) (node (lf 9445602264933595480224) (lf 918834391085056054) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1990885) (lf 17181597708) (lf 1990885) (lf 1990885)) (node (lf 8255266875) (lf 828759099197292592) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 8707709970787567370278) (lf 2617319431)) (node (lf 62126769446959) (lf 1008913531129298998) (lf 62126769446959) (lf 62126769446959)) (node (lf 59928551710733) (lf 1117004865827602478) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 6789068426640514777096) (lf 7449976939) (lf 7449976939))) (node (node (lf 46730922074131) (lf 3375425) (lf 1153049059901898802) (lf 46730922074131)) (node (lf 7010591510958326464662) (lf 1117004870861127756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 9150449853951027707962) (lf 64327135043605) (lf 64327135043605)) (node (lf 1080995317913796814) (lf 1153052355618258952) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12819112079) (lf 3342701) (lf 1099008065410072684) (lf 12819112079)) (node (lf 16980091067) (lf 7600923333064909127704) (lf 16980091067) (lf 16980091067)) (node (lf 1728715) (lf 8855392028460266979400) (lf 1728715) (lf 1728715)) (node (lf 16980582645) (lf 8707655914397899292686) (lf 16980582645) (lf 16980582645))) (node (node (lf 15637815433) (lf 1116982327987077144) (lf 15637815433) (lf 15637815433)) (node (lf 97926681115941660810297348) (lf 954868685662224448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 1044951123033391140) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050675347516) (lf 1098979474886524984) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1677795333) (lf 3195157) (lf 936849888971784234) (lf 1677795333)) (node (lf 16308953267) (lf 918836583665713187) (lf 16308953267) (lf 16308953267)) (node (lf 1062970472298815690) (lf 7527109351664846848054) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727060930661) (lf 8781388844198808289288) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1745045) (lf 3424585) (lf 1153049060304551992) (lf 1745045)) (node (lf 12416639129) (lf 1117015865977405536) (lf 12416639129) (lf 12416639129)) (node (lf 778311) (lf 9150512904345811009594) (lf 778311) (lf 778311)) (node (lf 132507192074417) (lf 114360349671436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 352291) (lf 3309941) (lf 352291) (lf 352291)) (node (lf 12953575611) (lf 8855355973274968883224) (lf 12953575611) (lf 12953575611)) (node (lf 16980353237) (lf 9298167931624653324364) (lf 16980353237) (lf 16980353237)) (node (lf 16712130743) (lf 1153025967741452302) (lf 16712130743) (lf 16712130743))) (node (node (lf 129204227498123) (lf 112161730093132) (lf 129204227498123) (lf 129204227498123)) (node (lf 6912794631) (lf 954876382243618894) (lf 6912794631) (lf 6912794631)) (node (lf 16443547813) (lf 140748897542186) (lf 16443547813) (lf 16443547813)) (node (lf 9445872513900345131196) (lf 129756332032108) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1204359) (lf 17249050865) (lf 936845490522554404) (lf 1204359)) (node (lf 1062952877763674276) (lf 112163272884270) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912455614601) (lf 1116992771199516718) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 116012436914236) (lf 1908841) (lf 1908841))) (node (node (lf 1207006482449645572) (lf 3195179) (lf 1153022671488221232) (lf 1207006482449645572)) (node (lf 16443187349) (lf 954870336271843392) (lf 16443187349) (lf 16443187349)) (node (lf 1071971074416656526) (lf 9150485880549023481910) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 139104127590573) (lf 7010591485112017682440) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31337759301641) (lf 3440987) (lf 8781713131959281877052) (lf 31337759301641)) (node (lf 67624059232299) (lf 900803493190025240) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973385241) (lf 7822338327135587500096) (lf 5973385241) (lf 5973385241)) (node (lf 1990771) (lf 1062953972912341004) (lf 1990771) (lf 1990771))) (node (node (lf 56628540203047) (lf 136352529055779) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691323553) (lf 105564659515438) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214430625952) (lf 116012436488200) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141303956054201) (lf 792724804620124198) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 140751448342564) (lf 4630618117)) (node (lf 61027123585067) (lf 864791188510081078) (lf 61027123585067) (lf 61027123585067)) (node (lf 5302231115) (lf 1116998268757737518) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803301) (lf 140753461993582) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 149536802717708) (lf 3178809) (lf 1098992670099800112) (lf 149536802717708)) (node (lf 93694038668630720082395158) (lf 1008916278633300040) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1080987069898670280) (lf 8855446061760190873654) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13503521126143666995278) (lf 8781505937789120135176) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3959644179) (lf 3309923) (lf 1044949475913433156) (lf 3959644179)) (node (lf 173727132655674) (lf 9297978751853001097240) (lf 173727132655674) (lf 173727132655674)) (node (lf 16711884953) (lf 9298167925027583557696) (lf 16711884953) (lf 16711884953)) (node (lf 68727329300565) (lf 140748226936846) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 15637815463) (lf 900827138058944536) (lf 15637815463) (lf 15637815463)) (node (lf 614467) (lf 1116992774689718326) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1044951121556996110) (lf 1990887) (lf 1990887)) (node (lf 16980598971) (lf 1044931881311469616) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4765048839) (lf 3178765) (lf 1098992669428711462) (lf 4765048839)) (node (lf 12953460909) (lf 1080971125167358006) (lf 12953460909) (lf 12953460909)) (node (lf 12249124504285601153092) (lf 1008922871206674478) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040960235) (lf 792721504474628104) (lf 16040960235) (lf 16040960235))) (node (node (lf 1243039678253408260) (lf 3506497) (lf 7231970454783723536440) (lf 1243039678253408260)) (node (lf 9076653869361651826838) (lf 1008919577168183374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771141) (lf 7822320309438543102010) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856913457) (lf 140747017928716) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12751995022) (lf 3375473) (lf 140753864622196) (lf 12751995022)) (node (lf 1548461) (lf 9150449835259330035736) (lf 1548461) (lf 1548461)) (node (lf 1810525) (lf 9150593976835685220424) (lf 1810525) (lf 1810525)) (node (lf 16980549861) (lf 1153019370671587342) (lf 16980549861) (lf 16980549861))) (node (node (lf 1044931881714614408) (lf 1135014318682636312) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 125908377215173) (lf 1135012670757371968) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 116012436733990) (lf 7315693637) (lf 7315693637)) (node (lf 141304224768245) (lf 1062952876890751036) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 13490004103) (lf 3375385) (lf 1153025969620500522) (lf 13490004103)) (node (lf 8929061901273685835922) (lf 954865386523361338) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 61028197556295) (lf 8855274924974350483510) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788193594314408036) (lf 6494019600652427411464) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1677910023) (lf 3359055) (lf 936853188714676284) (lf 1677910023)) (node (lf 1581241) (lf 1135043456478969976) (lf 1581241) (lf 1581241)) (node (lf 103367511432038938879508502) (lf 9150539925943575281722) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419347177) (lf 828759092217905164) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1400995) (lf 3408249) (lf 1400995) (lf 1400995)) (node (lf 12819325111) (lf 8265069170114444247064) (lf 12819325111) (lf 12819325111)) (node (lf 2072797) (lf 9298167932724164952142) (lf 2072797) (lf 2072797)) (node (lf 2023607) (lf 1071971070053826574) (lf 2023607) (lf 2023607))) (node (node (lf 1053936882281627786) (lf 123156845821987) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13490512007) (lf 1080980470345105492) (lf 13490512007) (lf 13490512007)) (node (lf 7986815079) (lf 950362887279837232) (lf 7986815079) (lf 7986815079)) (node (lf 9445872510601273245884) (lf 140753058922600) (lf 9445872510601273245884) (lf 9445872510601273245884)))))) (node (node (node (node (node (lf 155655) (lf 17249001663) (lf 6272640672762163413028) (lf 155655)) (node (lf 130304007577771) (lf 131954482970736) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259987013) (lf 1135030262943416416) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 140751649767472) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 3178789) (lf 140751448391722) (lf 1006739467)) (node (lf 12685041829) (lf 1116999922454822970) (lf 12685041829) (lf 12685041829)) (node (lf 12322920488879339913230) (lf 7600923349557583544374) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507057873069) (lf 1153014972222357512) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10268893331) (lf 3391829) (lf 936856487249608764) (lf 10268893331)) (node (lf 16711622809) (lf 864785696656195608) (lf 16711622809) (lf 16711622809)) (node (lf 1728711) (lf 9150666026733141884986) (lf 1728711) (lf 1728711)) (node (lf 132507057660081) (lf 855781789896425484) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1315106069256880132) (lf 3187075) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 35738356260921) (lf 8855392002071987912728) (lf 35738356260921) (lf 35738356260921)) (node (lf 1585320401457348696) (lf 9298276022413756923988) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 13872496543863466164280) (lf 114359947919380) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597579) (lf 17249018049) (lf 1153022670682914852) (lf 1597579)) (node (lf 61026184060971) (lf 123158389325870) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595131529) (lf 954865381221548078) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 116012436930622) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5301723143) (lf 3178801) (lf 1153024870511509552) (lf 5301723143)) (node (lf 1098981675520901284) (lf 1116998268757737507) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 132505178595533) (lf 8855355989767643299894) (lf 132505178595533) (lf 132505178595533)) (node (lf 8855504637150434525356) (lf 8781478916191355863048) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10330573028832560988168) (lf 3375457) (lf 936856487383826494) (lf 10330573028832560988168)) (node (lf 103916399648939) (lf 1116976278525034520) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973286937) (lf 7822347334334842257472) (lf 5973286937) (lf 5973286937)) (node (lf 16443662515) (lf 140750642249740) (lf 16443662515) (lf 16443662515))) (node (node (lf 88859811120685952352403462) (lf 819744752580083736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197728433) (lf 123156845821998) (lf 141300197728433) (lf 141300197728433)) (node (lf 876647) (lf 140751649439752) (lf 876647) (lf 876647)) (node (lf 9445854497302006923448) (lf 801734202898137130) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 11074084997) (lf 3260675) (lf 6789167522324991524902) (lf 11074084997)) (node (lf 61027123585039) (lf 918841538581725238) (lf 61027123585039) (lf 61027123585039)) (node (lf 13758980235) (lf 1008916274136809518) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 720654014831771656) (lf 15638241481) (lf 15638241481))) (node (node (lf 3422740499) (lf 3195197) (lf 1153052358302613552) (lf 3422740499)) (node (lf 105015777091763) (lf 1135017070347386952) (lf 105015777091763) (lf 105015777091763)) (node (lf 679955) (lf 9298276005921082507318) (lf 679955) (lf 679955)) (node (lf 16175194347) (lf 1044949471886901256) (lf 16175194347) (lf 16175194347))) (node (node (lf 12617777300) (lf 3260777) (lf 1153051260133146692) (lf 12617777300)) (node (lf 106115557187757) (lf 7822257240352062128152) (lf 106115557187757) (lf 106115557187757)) (node (lf 680011) (lf 9298077857433082495048) (lf 680011) (lf 680011)) (node (lf 139104933028083) (lf 936838891976294414) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11879620745) (lf 954870333587488792) (lf 11879620745) (lf 11879620745)) (node (lf 46734412161093) (lf 1008908582655885370) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 116009886548010) (lf 1925283) (lf 1925283)) (node (lf 16846250171) (lf 846774597218435122) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208351879) (lf 3375377) (lf 6936768498711723900970) (lf 11208351879)) (node (lf 32439284424723) (lf 1135014320695902262) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510062301381) (lf 1117015860944044078) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943819) (lf 114359947821064) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268876933) (lf 3227973) (lf 8560145035292481929272) (lf 10268876933)) (node (lf 66524279136281) (lf 1008922877850550356) (lf 66524279136281) (lf 66524279136281)) (node (lf 9003002018649834406036) (lf 7822338323837052616762) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1657386792527921200) (lf 96767761055756) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 15100813465) (lf 3506545) (lf 15100813465) (lf 15100813465)) (node (lf 35738356244535) (lf 8265042148516679974936) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369941) (lf 8265069198701746569292) (lf 8389369941) (lf 8389369941)) (node (lf 8121147507) (lf 936852086116024334) (lf 8121147507) (lf 8121147507))) (node (node (lf 58827831894059) (lf 102266125443130) (lf 58827831894059) (lf 58827831894059)) (node (lf 8412634141899923931268) (lf 1080973873275338824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 950363986388828202) (lf 15906709733) (lf 15906709733)) (node (lf 141304224719085) (lf 1071961175657136190) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577847487) (lf 6936741473815424745508) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 138550008840259) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101532535098123534404) (lf 837769590141796398) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15638257831) (lf 950362887816708152) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 3309861) (lf 7231925414389403238448) (lf 2885804043)) (node (lf 16443138213) (lf 900825483422752832) (lf 16443138213) (lf 16443138213)) (node (lf 131405666967751) (lf 9150449851752004452406) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091621) (lf 8781442887394336833544) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237139) (lf 3359063) (lf 1153029269363392572) (lf 1237139)) (node (lf 34638710399019) (lf 1008900884732313624) (lf 34638710399019) (lf 34638710399019)) (node (lf 1630359) (lf 7600959383852160712768) (lf 1630359) (lf 1630359)) (node (lf 141303419117745) (lf 855785088431357964) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 15369347237) (lf 3416479) (lf 15369347237) (lf 15369347237)) (node (lf 11806208975238779568176) (lf 9150593950447406153752) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709890896033) (lf 116009886015530) (lf 123709890896033) (lf 123709890896033)) (node (lf 141303956300021) (lf 7010591491709087449108) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 1089541) (lf 141304224751857) (lf 1153024869706203172) (lf 1089541)) (node (lf 34637904994319) (lf 138551552344110) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262142083443769540) (lf 1135009369000722478) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282196222757368004680) (lf 1071972722945146948) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13892706439) (lf 3195187) (lf 1153025970023153712) (lf 13892706439)) (node (lf 1499191) (lf 1135012667535654947) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 8855364996966898057270) (lf 123709085556937) (lf 123709085556937)) (node (lf 1957999) (lf 936852085713371144) (lf 1957999) (lf 1957999))) (node (node (lf 119309428007061) (lf 3490145) (lf 1071971073275052094) (lf 119309428007061)) (node (lf 855787295844221098) (lf 7379517368183718068248) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16711885013) (lf 9298086860234290741312) (lf 16711885013) (lf 16711885013)) (node (lf 2007157) (lf 17181573132) (lf 2007157) (lf 2007157))) (node (node (lf 1035927981061849222) (lf 837759151089598488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7121298999747529801888) (lf 837769597792239670) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 106994141370981130044981282) (lf 127557509644300) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389615723) (lf 1071950180540858410) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13221798021) (lf 3326211) (lf 936846590168416294) (lf 13221798021)) (node (lf 91277957943850287122137102) (lf 1008906378532012067) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 954875276826345518) (lf 1679437) (lf 1679437)) (node (lf 16712016073) (lf 7010402333927667777544) (lf 16712016073) (lf 16712016073))) (node (node (lf 12013723795) (lf 3326269) (lf 8781532982476628590642) (lf 12013723795)) (node (lf 105015642841239) (lf 1008918477656555596) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728659) (lf 7822284280641524072506) (lf 1728659) (lf 1728659)) (node (lf 16175194319) (lf 140751448113160) (lf 16175194319) (lf 16175194319))) (node (node (lf 14765490324) (lf 3195245) (lf 1071984268622545000) (lf 14765490324)) (node (lf 1548475) (lf 9297996766251510611992) (lf 1548475) (lf 1548475)) (node (lf 1810643) (lf 9150512912042392404040) (lf 1810643) (lf 1810643)) (node (lf 16980549875) (lf 936842190511226894) (lf 16980549875) (lf 16980549875))) (node (node (lf 15637717129) (lf 1080953530968047640) (lf 15637717129) (lf 15637717129)) (node (lf 55531042086981) (lf 900825490133680192) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 950352990869733412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 68727329235005) (lf 882806692772347960) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 7305658333200028598407) (lf 3522833) (lf 1153019372550635562) (lf 7305658333200028598407)) (node (lf 11289920815357025861650) (lf 878307492936286266) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8707854109071898132676) (lf 1135043453861691438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 6272631650169745866760) (lf 1941613) (lf 1941613))) (node (node (lf 14295441557) (lf 3293511) (lf 1153029269094957112) (lf 14295441557)) (node (lf 1405189058262908952) (lf 1080987066810892384) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 974937) (lf 7822347331036307374138) (lf 974937) (lf 974937)) (node (lf 132507192107185) (lf 17181179916) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 15101075617) (lf 3195253) (lf 15101075617) (lf 15101075617)) (node (lf 1432179870104207406) (lf 7600977376260437671960) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 16980386013) (lf 9298113888429124780108) (lf 16980386013) (lf 16980386013)) (node (lf 16712130803) (lf 8560145012202737745934) (lf 16712130803) (lf 16712130803))) (node (node (lf 10994736881380117200906) (lf 105564660326464) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302198343) (lf 1008918478260535372) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 1062965521945559082) (lf 15906676933) (lf 15906676933)) (node (lf 141304224653501) (lf 1044942876427747396) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1335429) (lf 140753999085758) (lf 6567833613938326896676) (lf 1335429)) (node (lf 8707709976289488486564) (lf 107214866432046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614661) (lf 954863182198259758) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 140751649833016) (lf 16577781927) (lf 16577781927))) (node (node (lf 111062084075659) (lf 3227943) (lf 7010591507102250238000) (lf 111062084075659)) (node (lf 16443220153) (lf 918839882200670272) (lf 16443220153) (lf 16443220153)) (node (lf 131405532684431) (lf 7822320307239519846454) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091565) (lf 8781451894593591590920) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12282159239) (lf 3539287) (lf 8707908141265799938108) (lf 12282159239)) (node (lf 33539064487963) (lf 819738698689396760) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510288981) (lf 9150485886046581620800) (lf 6510288981) (lf 6510288981)) (node (lf 9445818464107209818288) (lf 140750105313292) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 15369347237) (lf 3539325) (lf 15369347237) (lf 15369347237)) (node (lf 1441187619047669808) (lf 9298275989428408090648) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1153045214430691536) (lf 950360685572194312) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 141303956283577) (lf 114360216453156) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 4630585349) (lf 141303956119745) (lf 1044949473765949476) (lf 4630585349)) (node (lf 25841409253391) (lf 878304194132918326) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769480) (lf 954868679756480558) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915977) (lf 17181597904) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288457225) (lf 3359031) (lf 1044949474571255856) (lf 3288457225)) (node (lf 34638441930791) (lf 918844288233209928) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008921229322191048) (lf 8855392018564662329398) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856700463) (lf 936853185225015304) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7969822186296669536392) (lf 3195235) (lf 1153051259730493502) (lf 7969822186296669536392)) (node (lf 1126004372998078634) (lf 8264961083723387158552) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272217) (lf 9298113881832055013440) (lf 15101272217) (lf 15101272217)) (node (lf 68727597867109) (lf 140753863868428) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 15637733541) (lf 864780748853870616) (lf 15637733541) (lf 15637733541)) (node (lf 1597507) (lf 954863188104085558) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 950352989393338382) (lf 1876163) (lf 1876163)) (node (lf 2072827) (lf 846773497706807344) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4764803079) (lf 3178761) (lf 1153024869840420902) (lf 4764803079)) (node (lf 7583703087) (lf 1080963973643681827) (lf 7583703087) (lf 7583703087)) (node (lf 51132458639373) (lf 1135019264605519918) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742763) (lf 936830095480487944) (lf 7315742763) (lf 7315742763))) (node (node (lf 46730922074117) (lf 3408193) (lf 1153051258925187122) (lf 46730922074117)) (node (lf 9076653869361651925158) (lf 1135019269370642508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632900) (lf 9298023806540972556346) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 1153055654153191432) (lf 1974385) (lf 1974385))) (node (node (lf 12819030159) (lf 3162479) (lf 140753327751276) (lf 12819030159)) (node (lf 1581245) (lf 7822284261949826400280) (lf 1581245) (lf 1581245)) (node (lf 2056403) (lf 9150539933640156676168) (lf 2056403) (lf 2056403)) (node (lf 16712114405) (lf 1153018271159943182) (lf 16712114405) (lf 16712114405))) (node (node (lf 15637880969) (lf 1116976278525206552) (lf 15637880969) (lf 15637880969)) (node (lf 97926681115943859833552900) (lf 1008911881190768704) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1071972720797663268) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675216444) (lf 140749837697080) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4899151881) (lf 3277077) (lf 8781478934883053535274) (lf 4899151881)) (node (lf 12550824083) (lf 918836589504331834) (lf 12550824083) (lf 12550824083)) (node (lf 1062970472097464516) (lf 7600896327959819272246) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722662989) (lf 1153011673687425032) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 14295408773) (lf 3457353) (lf 1153051259327840312) (lf 14295408773)) (node (lf 16711622839) (lf 1135030264486920288) (lf 16711622839) (lf 16711622839)) (node (lf 974919) (lf 9298086856935755857978) (lf 974919) (lf 974919)) (node (lf 141303419363537) (lf 140748628738060) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 417827) (lf 3342709) (lf 417827) (lf 417827)) (node (lf 12953575611) (lf 9150503878454858579992) (lf 12953575611) (lf 12953575611)) (node (lf 1810645) (lf 9298276018015710412876) (lf 1810645) (lf 1810645)) (node (lf 2023667) (lf 936856484162600974) (lf 2023667) (lf 2023667))) (node (node (lf 129205167022219) (lf 112163273670732) (lf 129205167022219) (lf 129205167022219)) (node (lf 98531217785703672605851654) (lf 1008919577772163150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 140751649718314) (lf 15369543845) (lf 15369543845)) (node (lf 9445872513900345000124) (lf 130855843659886) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1335431) (lf 17249050849) (lf 1153018272636338212) (lf 1335431)) (node (lf 1062952877965025444) (lf 113262784528430) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 119311039013061) (lf 1135007169977434158) (lf 119311039013061) (lf 119311039013061)) (node (lf 66528037642343) (lf 1062965523153518652) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1171471) (lf 3244331) (lf 7010609521500759752752) (lf 1171471)) (node (lf 12684927125) (lf 1008911880586788928) (lf 12684927125) (lf 12684927125)) (node (lf 1071971074416623758) (lf 9298059833138968330294) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 130307497500845) (lf 7231952413996934955016) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31337759285257) (lf 3473755) (lf 9003074060844199149628) (lf 31337759285257)) (node (lf 34638576115755) (lf 918817891967942680) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 8265060184905422045248) (lf 6510288969) (lf 6510288969)) (node (lf 7852679219) (lf 1071961172301299724) (lf 7852679219) (lf 7852679219))) (node (node (lf 10846928735012479320070) (lf 94568939978776) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 141300197744817) (lf 109962706092078) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214162190496) (lf 114358336872456) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 9445854497302812360920) (lf 114360350670886) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 2483200005) (lf 3195139) (lf 1153049058962374692) (lf 2483200005)) (node (lf 61026049810447) (lf 878307492667850806) (lf 61026049810447) (lf 61026049810447)) (node (lf 7181279307) (lf 1135012667535654958) (lf 7181279307) (lf 7181279307)) (node (lf 132506789388489) (lf 87970057125896) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 149536802717704) (lf 3211577) (lf 140751448440880) (lf 149536802717704)) (node (lf 93696104730989123407855654) (lf 1008916280780783688) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080987069898653896) (lf 9150593966940080570422) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13503521126143666995246) (lf 1153025967338799112) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3959644171) (lf 3342691) (lf 1062963874422947908) (lf 3959644171)) (node (lf 1423205656265465914) (lf 7084387477402337886232) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 9150593986187708924056) (lf 9150666030031676768320) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 13724936103172250681444) (lf 6125057700878335901710) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12416508041) (lf 918823944382414872) (lf 12416508041) (lf 12416508041)) (node (lf 1614019) (lf 1135007173199233078) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1062965520066510862) (lf 1892547) (lf 1892547)) (node (lf 2056435) (lf 1062946279820984368) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9597689991) (lf 3244301) (lf 140751448358950) (lf 9597689991)) (node (lf 16174686381) (lf 1116992771199516707) (lf 16174686381) (lf 16174686381)) (node (lf 12249124504285601153036) (lf 1080980466318344238) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846266603) (lf 828750301493657608) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876947) (lf 3522881) (lf 936852088934596664) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 1008919579315667022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307415701) (lf 8265042167208377647162) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722695729) (lf 738671705165299724) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12751913102) (lf 3408241) (lf 1153052362060709992) (lf 12751913102)) (node (lf 16980091053) (lf 9298023787849274884120) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 9298167929425630068808) (lf 6510321749) (lf 6510321749)) (node (lf 16980549845) (lf 6936804512115580141582) (lf 16980549845) (lf 16980549845))) (node (node (lf 1044936279761125512) (lf 11544059950) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 117111478853765) (lf 918844286689706056) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 950356289807319082) (lf 7315693605) (lf 7315693605)) (node (lf 141304224768237) (lf 140750106132540) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13490004101) (lf 3408153) (lf 936856486041649194) (lf 13490004101)) (node (lf 12685090995) (lf 954870335869190202) (lf 12685090995) (lf 12685090995)) (node (lf 61028197523471) (lf 9150422830154240180278) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429734148749317144652) (lf 6789167505832317108232) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 3691192343) (lf 3440975) (lf 8560145037491505184828) (lf 3691192343)) (node (lf 12953526425) (lf 1135043458626453624) (lf 12953526425) (lf 12953526425)) (node (lf 1777875) (lf 9298113878533520130106) (lf 1777875) (lf 1777875)) (node (lf 132507057856721) (lf 846773490995822604) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1466531) (lf 3424633) (lf 1466531) (lf 1466531)) (node (lf 12819325111) (lf 8855364980474223640600) (lf 12819325111) (lf 12819325111)) (node (lf 794719) (lf 9298276019115222040654) (lf 794719) (lf 794719)) (node (lf 16577781943) (lf 1098992667818098702) (lf 16577781943) (lf 16577781943))) (node (node (lf 8633913990596238000266) (lf 123156846370912) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503843527) (lf 1117009267364134996) (lf 15503843527) (lf 15503843527)) (node (lf 7047274567) (lf 950363986791481392) (lf 7047274567) (lf 7047274567)) (node (lf 17249034487) (lf 1099008062188847212) (lf 17249034487) (lf 17249034487)))))))
set_option maxRecDepth 524288 in
private def p42956 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19a41858ecb04d222bc4208895034210e412280531ca200b40ab80d083ef3b240bc8013009e07f47218ec108e619a422c81f71d9547861508eae92e31c1476748c7930e22f243acecf041a21d23a2c28f1d2919ee73d867b0e8a07247634879a3da21723a2c20d23c23a540e28ea1056e3adc1438eaf0e8a1f347648ecf10eb0e7c43a4745a3c23a5414381c51d421e0c2ea85db1cae1804463862f080a47cc3a28971108a232443c862aa3f30efc02785f707cd21e610681c51d420adc75b91f910f23b228fcc6d923ef3b3c8fac8091d9547ce26884d51d8225be1df804f0bee0fa2463c20d038a3a843c185d523c23a542ed8e5712862104463894f12de1d1439f84d109aa16ac76083bf009e17dc1f5844f050e21e43408ec8a3630ca48bf48799d5e0d0c1c28ecf10eb1c14131467b9cf6478474a85db1cae08340e28ea103923b1c2ea87830c0221d426884d51d820efc02785f707d60fa42278405050e18bc7578943128e2104424894f11823b3c8f986d70e0a1be47648ecb0f9a195433d48759cf607247638601038a3a843c185d523c23a5439785db1cae05e46ce88791d820efc02785f7050e21d4315862f0dae10141f483e70ae6139c28085030a5e14ac8d882ed117e21044b787450f923b3c73383ad107146c636b8eaf077e39ec76386011d421e0c2ea872f02e60e14767838710723adc3e4880310121d143fd8ecb0c3625b42328689107a126413a889319621adc0d0487582e625044a1883d1082224c43a8439000246c243cc1c91d8e18040e28ea10f0617540b985db1cae010443c86d70c5625044a1883d1082224c43a84392363001c06d48798bb6395c02081c91d8e180410681c51d421e0c2ea817310f220f444981a123e622fc420896f23621d128f9cea105da47c61c28262a36308348f08e950f9246c476487cd23df0a1c75751b18be21a9432e8663236121e61dc85d511c625044b683d70c561d1422786790f921aa4764484d909a21e28f6c9871135478610681c51d420acc0b9871f0bb6395c062826d115a20f44a088bd03923b1c2ea87830c020bb431583850dae098a2edc20d038a3a842ed8ec90be206c40e4829f051a0a8c73d8ec71d5e3a5476681730c020acc2ea871f23c21f2476787050d4a19743318ecb1d0608e418a81a104d647a644a8989115d478638f8177038a478475045db838a3a8414f828d05463abc74a8ecd0f9a05dc38f85db23c306c40e48e7b1d8e0acc3c1873f12da20f444988ad08724776003826c88f3006c0fe447388f21544239420da3ba3b042fb820f1d9208347578e4304063a0c0ca808b0cae478472b91e31d2a0a3c76685db1d9a1f3472b80390116195c6ce91e923d71a0404e895310c3249443051e9877e113c1f383eb23cf14b48f2c57709cd478e01c83bf011605d418a80c503de226c41e885d10e6027406d844f09a20faa8f0c65702ea0a6414682a31d423a5476683150bb61f3438f81ef1136227c41e8845118a25b4458833f0e7e0b9413551dd9c86080c741808b041e3b2432b8175041a3abc2ee8459007a478474a831503de477444d51e1807a0ee4146828f1cae3b3426a809d07ae477e42f88e792f2239a8eec83d239d476e0aa8146a39b022c04e49f58116390a4f9c263073a399a0fbcba113ea08e41228e831ca207dc04881f883ef19a476586631d92194c5d081f71cf647341218e8d1d6e0ca474a89f306fe2ed24f9c9f305663a840e281d31ce63b1c2ef86d90cfe06148ecc95123af25e444541f78cd22e848eb81f71d96198c76486530b7627d403381af06fa3adc1188e8d036206f47398ec70bbe1b642fd867f129a20f4058895708f61af28ebcecb1ca2091c1c08eb6a3ab177c8e9c03f03154746336809503fd473e42e809c9273211449c85aea39b39ec4fa8251174246cc115822d2397394476591c98122471e33481fc8d5b15ac29585988d531aa42d986ac9d1f05d402c823703453a2e1e38ec09d0b43cc88a838722653a0602a8601034539f673e8e811d1608f47474e81844e088c75e4e7d9cfa3a141188e80a38b19440e485e70439470e1ae819501e20ab28e0c0950ab5392e39385e90ec539267258e491d0208947274e49845e088c7244e4b9d16392c11d8e7ca37f13fc049855aa37b02443318200a3770e5c8dcc97f130223628dbc5930b2220442ac8498a36b0c545cd48f792ca23da8d9ce7b1d1a088474151b19d0608e476551af84b2094c59251ad84ae2f628d5c535106a166a8d4c4a50886126a8d3c6690da94696194827d0b8608028d1c5c303f5468633581fca33f1f1c3e285ce887318040d2443388721404219519d877e13842f983ea8ccb199c332855aa33711242ad86650941466629d8138a32f24a48cac98f120d464e4c78928a323112c250518f82f205ec0ef518d8a261ffc2ad49038a26202c2ad485390a6240a8c5c30301de04da8c4c3f90886128c24d518787f2127a8c2c7c31029460e257856d0b2d46063de87faa2ff19a4100413b83fa19ac336855a826304ec2828130a2fb043c0af469b8bd21942344c6890d36173a8bdc68b0d3a173a8bcc081086945de29482e70f1145d62bf85170abe16228b9c5610b1545c67658ec90db63a328b7c57f0a4616328b6c56122d715fc2c2c5230b0945a60ba823d061e07aa8b3c171030d) (q (ReplayFast.packedGroup 6 0x226c49a884983da00342d74741841206cc75081b71d8e1e0c2ea894112da18bc3a0840523e5211610481b71d8e06cc75081f71d1a0e34422828f1d9a17543c188411d6e0b341a592011d961b7412d862b115625e44a2434b841207fc74181f71d1a05e41a5484183fe3a0c0fb8e8d04461d14420484583ee3a340ff8e831d2a0c5442085ad844616b475b4841832607dc746820903663a841c681b71d8e07fc741817503d6226c41e88a7118a096c19f86d70dba1b7c3e48ecb1d92197435245ad83fe3a0c0fb8e8d044e47da1a5c227044a3b2c72886150427019c0d7420986960a0474a818d0426227c42288b1069607fc0fb91b304120c2c42442139cf60d2c0e68ec70c0207fc0fb91b31d06084c2d6830b041116b60ba81eb03d216ac002800b034647a4137434b83fe07dc8d98e7b1d0605d4750834b0b5a3a5415981a1112a210444e88af23423abc18a893b0b5607aa8d0c1ff1d0605d414f8e57018a09b438f9226842707fc74189f5042516b60fb8ea103fe46cc74181750b5a0a1c90e483b82ea224c44d81a3000a07b22d6c1f71d1a0e348f7434b8b5207dc0ff91b31cf63a0c0ba91cb06963abc143829f1d2a395c8d080c5000a20ea1a5c1f71d4239ec3018ecb03fe46cc741834b0b5947f64048eb6a3bb47dc75b51cb9d4239ec3018ecb056e0c922d6c1f71d1a0e340ff8e8302ea16b472151a183fe07dc8d98e7b1d0605d42d385a90c0207b4763889d113e073442088451d42225445882b323ba067a109c1ff1d0605d48d081ed062a195c75782131d9146d644f88971d1d468e3e68ec8940b22b475b483b84da47a40cf43739076003a1a5c745064b480475b420983fe3a0c14982811d5e46d474a41ff84123a840fb8e8d03fe0e2c75b838d1d5e0c940c68179245e07e20ffc1f71d1a48bc0ff8eb7069639ec0db818d03ee3a340bc921f03f207f433186691d961c545ec8ba906e608cc8fe8e50869707fc75b818d04123a840bc834b05663a5419481f903fe3adc1048ea106960acc74a8329055e06340bc8023234609f21a5c1f71d1a48bc0ff8eb7031a07dc746817903f207f43348ecb045a2e741b98b9883ff06341048ea103ee3a340bc81ff107a224c1a58e7b02e608a415b81a1033e180c02c91ca86972814918818d03ee3a340bc921f06962ea290fc1b71d8e06340fb8e8d02f21b7c33d8ec8a3fb019c0fe85bb035d28160fb8e8d245e07fc41e8893245a082475081f71d1a198c3348ecb0e2a08c40db8e7b02e60adc30181a083ff06340fb8e8d02f2229c91881ff0dae096c1a5c23123f907fe91888c50326063410481f71d1a05e41a58bd913e2487c76491710dbe19a476381ff0c12173c13c81b706ca3a8473d82b7140a2ec290fc193031a05e433181ff0d4a0c2c3e48351243d48c60fb8e8d245f0244910434b918a229c0fb8e8d069648b43348ecb22e208c412d522d831a48b2910ce51016a390a1a5c193031a05e433181ff0d4a1f24185834b243f0cfc7574a058ef20b5a49dc173056609aa104c93b0cd2082249dc1b31cf605cc0e68ec703ee3a3476586dd031a0a4c14d82811d5e3b3474a85d50e3e08243318ec90e2a1f34502921e841308240c6830b02f207ea41fc83f001d08269108209109122ce4bc88c8915b05547334849836639ec0b9829b05323b3472b871f018a09ba104c1b31cf607dc7468179041208ac1168e511d960244334818d03f90826104829b1d9908260d98e7b115e210444a8173039a3b1c30081a300b2394404880091166212449d88ad107a23140bc85d50e3e16bc32981fd0412082c7578ec90f9a0d02916c17903f948ae335855aa4530ee42f084d507ad489e1508ecc88db11b4232855aa44b20f4456826ca447261c4564885824e215642a8884a4430a0474a49758ab211d2426c74301b621344ba5219889e486290fc6550bf619f42d7894d130e24d23fac7f50aa61ff290ece431d5e07dc74685ad061e02d475b921b9cce0554728521989a2135490bc3eb1d814856767865923e9484e1df83ea80db01b428952118f7e1cb2907c95912e548364c488a8a4173b2c728809122fd48261c6833c92ab21444aa5207930e224a902c6eb1d9d225e4228896927f16bc428893ea4070f0403484970c26100a900c8091d9d47fe35191fb8cbe19842ad41ad8b9e00b40d685cf005a1dfc8f0c11705b94686721808b03d121d644a8989113907de0d881f68e8b0c3c18f91ef1d2919ee33181fc83ef19ec76681f723c1176e0628268841b08d48ff8e8283ef07dc75b867b1d9a08341868744841b08340fb91fb1d0619ec76691a11cf6071475081f71d6e0adc33d8ecd02e6176c72b80911ca2072414780591d8e3a5421c80c510e946860bc833903f246841478330a3ff090c12091caa3fb07f43348ecaa3f7071475081f71d6e39ec15b867b1d9a05cc2ed8e57046a0c3c0e4828f1d8e3a5430080c5034221d68f482688b5b022c19e81e923da23120fbc67b1d9a21d41508eaf1d9207dc74186571cf605cc2ed8e57038a3a841478e95018a0acc18a82691162211444f89f503dd07de33d8ecd10ea39ec0b985db1cae08340e28ea102f207dc0e4828f1d8e3a5406282b323f602140488e511c86016401c8439112a210441f88af001e16b413651fb9cae3a54062860102e636740fe81f90b8a) (ReplayFast.packedGroup 6 0x3adc3f6c38706790f5e04881fc80b7224c44d805a844b0ee422c83d68013231c0d98e731c8600ec1128ec9050a3b342f18009061605c43e68d9e859347b44434225844a1f0c0044225844a05fc0d98e731b3a1fb4227846d1d82390c2f28043114e0b22467c92511d10b260d98e7302e20274164885e914f02140458e83040e19ea3f6c009061608940d98e7302e21fb4108820706663a0c721808b114e48540f748a7836639cc01d8171113e25e44458285119d1fb6112817f1b3a229c33181fd012a156c4b886a90fda3b3a8d0d207110d233e76685e30315229e7418e43036639cc004830b044a05c401d808b114e1aa438086ef1d8e3b2c2ec88ce914f06cc739803b04fe3abc004830b044a36743e488a723421a9c33091a38afa156a8d0c009061606cc73981710ba2367e0c5888b12f225de4648340914f022c0d98e73007605c4377868f0d0a3b2c45388cf8cb2134c0f748a7836639cc6ce85e50bb23b04763846d0e021a9a41ec657011616b48f681ec8d0706cc73981711126226c0d0805b04863a0c8bf8eca88731804317405b846a0c3c0f581e90b4e00140d340098012390a006c17f036639cc0b882010046024413e8e51055e01640d240098506395c13f8eaf00b606cc7398171050a3b342f1803f031622344ac8877111625e442f88891312250c4438987126a08940bf81d303720bcc7638e7b04fa180400a802b0186036c26884d51d8200242d9865307d60fa42278405013a18bc00687330b5d002626a8ec109a218040d98e7302e2178c01f818b111625e442f88891312250c341809d089e0fac1f285ef080a3b24317862d0f9a1ccc0048ece80b706cc7398171050a3b342f182831cae00fc0c5888b12f2217c4a8827f1d5e08942da85c30b921c740e981b91d8e39ec767884908723b2402d87c90d461a942278207114d016e0bf82250506395c13f8eaf050a3b342da85c30b921c740e98ec7037239ec76784391d9206cc73981710bc600fc0c5888b12f2254442488c910be221c4c3889b11260b841328e4306821a0c04e844f0d4e081c741831d061e0c6c75b805b047247d2341c085011620f221cc1b31ce605c42f1803f0316222c4bc89510c0222344ac8973111226244a187cd0e86134426a8ec10d06390c004c1b31ce605c401f818b111625e44a888c51d961804464885f110e261c49a889306820d0c21c8009000a16bc339809c887306cc739817108720d9c8fe46838c5a1a0c202844f07c5231636c88c4909306cc73985e30dae1be4382884891730ff401648a79c86473474148499d963b243e688c489a7227c164c9791116062a112ce8d09a6212418582c902fe06cc7398225035e070430a8ec71d96176436e88a71d060c9c1948eaf1d6e08c46cf48a7836639cc0b882270cb221060f5889f12f2222c0c24225861606cc73980671ca209fc75788b9110e222c4c38979113623244538e83044a023c420484989a60b24746817f036639cc0b888cf12ee46741008e83234216f438e8727035e3b3402980670382178c7288ec7011e061444389871136219449a81ed1092195c7658ec9240a1b5423d80aaa34325dc0bf82c9233a080474188cf04fa00740d788b9038217e430a88871d8e3b2c4c386dd0cb2255c35f519d82fe16ec2e181af003a09f2424c6590bf621228b4c65922d1367e45c83891b372224906825a92ef0b244a2c17f1289233e0bf88cf128b006c01181af0b7a09f2467c17f119e06bc00e806704fa39442e182251079233e2dd861504023b2c1138e8289a73a340bf8e7b09a608ac8d9822d045239447658eb7012246c2269c4d3130e221c45c48c784fe3aba45cc1b31ce6196c1428ecc915f06cc739883b8076390a32dc1710bc60612269ce7b02fe06cc7398171050609fc1428e571d5e3b3445788c71d0622ac1878eb71d9e202476586030cb220ea02dc1b31ce605c401f8183111a25644b985e31b3e366c4fa81ed0b4e16ac32d81a103461cfc3a1805b0ed6134c160854d1172263c48d48c7836639cc0b88eaf007e060c445897912a2178c46786690cc6468c46348cf9d1a390c05a8e5101220802463cec91d9645c4462c6550cf922be0d98e7302e23a3472b803f0306222c4bc88c91cf60c2c45588a71d0522ae44d889303d607a42d380050345229e18583291d6e21461c4833c908b222c4bc88c9067921060b881e8907b080474147a98dae1a8a3a2c52d0a251d060d983251ce516b644381b31ce60d2e01d832582e2060a104c03b03ff05c42ec818a83ef01348ce41b3831a08240ff8e830696196476585a703663a840fb8eaf050e3a543a082b1064907de0ff8e830696195c76485f10cb23b2c32985ab0b4608240db8ec703663a840fb8e8d071a16b475b830f240a1a9476787c90fce0cfc76688cf0f061cfc42889768b5b07fc7419215069708240db8ec7069617ec76585ad1d5e210419245ad83fe3a0c0fb8e8d0b5a08240d98ea1036e3b1c1508ecd0f060a1c74a834b0bf63b2c3a28eb7175620243d0c7a10a061ea23a2c20903663a840ff8e8302ea07dc746838b0e8a0ac40f582ed118e226a1a5c8451d5e0a1c74a883d06960abc3a0c1ff1d0605d414f82a11cae3b34062871f244a1d0241ec8451d5e0a1c74a8209036e3b1c0ff8e8302ea0a7c1508e571d9a1c7c2ea8741107a))) (q (ReplayFast.packedGroup 6 0x6bc15783708307016c75b800d1d1a088c0d98e73061605c47658659115a07aa02dc30b036639cc0068e8d02e20ca474188af110e261c44d92011d96089c32c81ea801b06cc7398e430076016c0068171059e0c2c1948e830306022c4438987113607bc32b86591d9211e476542cf915e221c4c3889307363a0c1678ece8737016c006817f036639cc0b881f903f6008c04885c30cd209f48d88e511d960abc73d824500b2067a167c05b059e3abc457888b12f225444438987113606cc73981710736212437c8ecd1d960a4405591db1ca10e6e02d839f117d0b3e144805b073606cc73981711cae3b3c2d68ec923aa22244c48943117e1c2c76382cf119516b60d98e731c8600ec006817f114e1c143f788650d52222c227897910be027223cc6ef13e5091e30481de841b22cc445405b907a016c1858eb7001a05fc0d98e7302e2091c74184791cf608342d688aa88f306f40d98e731d8e17641238e8300b609c41858eb702fe06cc739817105a206bc30a8ecb0cb208f442042d180ce01ac0af424780b63adc00680091d4205fc193832d1d5e0e1c1388bb1056e39ec5ce81891d96206412386170bf1062630a866908f206ba02dceb7001a0024750817f0366016c0ef81891d5e0e1c41e8bc1061e3a0c0fd81f9233a0244168815e83133adc02d889d00123a84763828b1d9a1e0c0d98e730bb206244448989128622fc76788cb836639cc2ec86d70df218ac2fd8eca917f0034131483b8cc607ea0c4c1b31ce605c441d818880b706f473d805b1d5e3b3c006870b074e098a02dc17f001a08340048ea1056e06cc7398171115e221c4c3889300b6068474186031d9619a40fd489d874e3b3a432c1b31ce605c414582891d9a395c2f191d2907b399c1d68ece8bf3084c72844d38a7a0cfe3b887a485a70d9c5cd42cf80123a843c1828b1d9908ee185833c8157196411f808f03d900360bf800d1d06227473d80ab00ce08ec757825d059e17e40d7423b8476003474189f509a50b3e11d889d1cf6003474180091d420b3475b883d1d5e0e1c1878271184108ee0bf889d1cf602ac03382cf001a3a0c0048ea11b3a08ec75788af1112222c4c48979117e232412e825f0bf206bc15782cd05a20b4c75b8387061e08f4176833f1d961e0476787c90daa20e424b85130b26399a2fcc8af110e261c44d86151d9645a4502423b801a3a0c721808b036639cc01d82111d92195c2ef889d1cf605c40c388871112261c4c4889b117e07bc11d8eb706da0da40de8ec700123a8414582ed0f063b3211dc00d1d0608447648657036639cc0b88e430116226c0f7830b12ae227473d80ab00ce05fc16681af037a16f42fc86151d8e09f476586d900461af423d80b0815700347418e51015608ec11f91dc81570034741808f113a39ec167817f036639cc0b884d31d5e232c16688af110e261c44d886503da195c32c8ec91d961bbc30a86d5035e11ec02980aa915f06cc7398171115d232e0d98e7302e23adc18781e9115b226c2d6c9870b5a390a269c00d1d0606cc739817104223b2472185df0cae00ec26981ec913b003474180091d4206cc73988cb115a394411bc059046e05c444e81a30b42169c0c282c90d0522760b88893112a261c4c48887113a06142d18682919706cc73981711d6e08d415b883d1d5e016c4c38887115f22bc0c1483d836639cc0b882111d9220f472148c78a02140c8db474192b2232a167c2cf1c851a0e047823703d90b3e329800d1d0606cc73981710076022c1678ec9042219747578ecb0e82221c4c3889b03de07b48b4830b04723adc73d84dd859a46721f5c87712b22232167c1b3001a19bc1ae821c840b1dd40c5c5390c9e1e92006c00902fe06cc7398171040a081c7578ec91c86177c01d818b111622344bc895912a221dc463800d1cae0fac167827d0046005401580c3055a08048bf80db0b66194c76584d109ba1a0433f87c90db21d8c76787931d8d13762278459242d0fae0d98e7302e2177c01d818b111a25644b9888b12f2217c0bf85b50b86172438e872704023b3400980850f9a1d0c90c809c859f0abc7218205036639cc0b882071d92177c01d80090316222c4bc885f110e261c449817f1b3a1a0c0098027010a07d404e82ad089e116476085f307d60f9c2e784dd0bf21dfc1fd84370a26183c30482cf1cf63b2c4b88eb68d070abc72182051d5e06cc7398171040e3b242ef803b0316221c4c3889302fe08048bf866b1d9623a475b86831cf60b4c40c468382fe180c34148e9855e06cc7398171059a39ec30181a1048a486a006c1b31ce605c41038ec90bbe390c01d82051d5e062c44389871126231c446895912e6222c4bc895102fe03341488ecd0f9a23a46cf8eb7236239ec8d982af04ea0034100917f0b8a3b2c016860300a60692006c1b31ce605c41038ec90bbe390c01d818b111625e44a88887130e224c0bf802703ea00342fc85a70c02173c3408ec708b217ac76051b3819a05fc6ce827d234a1c7439580950e7e156c3c08ecf0afa15c4424839f107146c60bf82cd04fa46942de801b035d367e3e681b31ce605c42ef803b00123a840c5888b12f223241c3834292e305c412181a091d306cc73985df0026013476084590d02194c10048c7836639cc0b885df00760024750818b111625e4464830b0652) (q (ReplayFast.packedGroup 6 0x4bf62218474910315fc0908585910226044958584910b221449952fb8c921e7a97cc57d0eaa0d843db881b0fed4bde417857d0eaa0d8494987f70ffa1eea97ac73917aa4bce26492eea5e3052c96ac339069e4b543eb52ef8aee1cbc07a84e6a5db49e45ea52eb81fe0b12424c77b10911d363ad874d1b3d4ba63db82cea3971cbc8e552e78ffa1a143fc52e58e9e367a93cc577099203d493c46858d0a49a23fec68f0eba1ff2971c3f90a254b863d2861d08294b7e1be811505b14b7621d8474a5b715b42578598a5b312d42cf52d781fe2ec296ac7b117814b4e4708994a5a31cbc3d052cf8f461e9c3a5883ca59b042492245898afe16224c6c52113194b2e3b58788a59315b4252846e931b26343eb52c792fa1e12940c2f525014b163b286af10214b0e8dc8390a583034c8f947bb8f761ee42e748f5930223d295fd22702414aee34792baa57b22044c088d907254aee34285cea57315bc419859a916325e445852b788f21e2a8e9c7750eaa474a95ac6b717394ace3b5878a859f0e0c16744d9898613620b3c53702ce166a1eec4e323de0f7435352b191fa219a4b0c6e712fe26044b052af8a5e48ba006c00d0fe94ab63b887a2a557206c193484b801e249442551c782fa471a954c5e70b9d4a9e26180d309b524361fc921091c324c4486486f91c221ba47ec99911f93b1e3aa87f68cf71ef41a88ec6825305f433d4121825213c409052a58f461e8428487730ede179c2ad86610b9d4a8e45b88d4a54312c4239529fa44a2362917c4c9245d47be26491ee873713241cd529d87de104a94dc9332533237c1cc496392ca258a94bc5050a221e8a94ac6950fe54a4e3b986310f3d4a4640d928f8ee2204a8e4c77d239247da917c753245d4a3634786852439229647088a4a30f12ac8c3498d8f120b5e16b898ca50722ac46b51c98f860dfc8e4928aa4e314a49415219a4e21e2207bc0f724314a2e08a815ea513110c2ad52878cde1fea497c8dd126224bc8b752858f863b1a92dc4c90aee496a941c125045e1e2216bc98f12f90b5616a851105ad48ee313923b0f094a06075810d24ff14c409a524d9042493293ec553066149ee261873909b549e63af84e6a4ef0cec1c9432786fe0c9a93ac11524e70e0c0ad52398a6e043417a9238a4e346544be48458afe14842b18844a3cf13248f3520b8ae2482c41685050b3549be26183c709ad22de4cc88b6a4db25f43c448f38aee23ca935c57f12fe2604495858c921f266448784fca4d31ddc3bd85cea4cf058c932d20b06f61444409526384ca0b02930d16f24bf27d41cb51e58992479292ec4c924b703ac29884e6a4b312d492bc5330b2d495629b924291bf238446f49f3925e0cec4f9525381d2493a928c253072d493e2be8361029524064b28900a49b1edc409524b80ee049a924c443093147268e48332a48f189c33c9116a48b0e040ad5243903e15bc2cd52418a4a48fe313878aa47b13342ad52338c6248cc3dc87f6a47713dc209523981d204d2919c63d2466173a91bc4f9024548d603b8122a4671a143dd87f28b0f147c2c3523186ea056a917c57509cd22ee4c088baa45b0494913c92b244b2604440521f8cf2459290ec7730ede173a90dc57123e54866072802c93e727cc1c95217933222dc1605215888648463678498a41b058c905c37b02b5481624986d4a4031f043df85cea3fb133490851f78f860e0440c51f5869e053a8f9c4c909cd47be1ec84e2a3bb132427151db8afa46da8eac931125d474e17b87a2801b15e432e86e90019472e3db91b786c21fda8d9c077017e46c604f815e907b18f441e519385c60e5a73dc74b0eae173a3a8c255072d1d1e41187710e8e1d443db8e7aa2e309c41974ecd8f620cec3eb4ecb8afa1fe2763c271066139ee4088d9f8d8e1b2c2e743798a7a04d2073c37901cd222e28e84c31115366e8ba8a05872627d649789f3926223724b9c5390c921e9a4b8c5790d2a1fe2484c775022a09c417b82d8920f03a40a548f381d6052a474c37d01cf04540ad40df81ce037c01648d18ae2232e29a88bf904a166a459c3f9086d22b642087d69157263c4c648a7882a241c4c788f2913b2604484489b8986145c26d8893a32e45d2445c4db024a241c4c7887e91071f0c3b8882706ee204a2fcc5350bf1219608481349093182440848458fae1624420d193131920f63b886310b9e1f0436388108c2f1d1c3a885ce8bf315bc418859a8b5b01c405f4479925e24c44c141878086061a1cfc52d0aee13921cdc57307b213921b8c2e90a52049a1b7c6190c2e144a193c7c3059f1df4409422f9306060e498888280b7488c443400d8bce1a9a004c1b3001a00240ec805b115e221c4c3889b001a00240bf81b31ce605c40c18eb7059a46744a2822f0402394474180ab23ed060e00481b3001a3a340bf8183055e390c05a8e51045f07ac0f14183801a3a340c18e8304460024750838b115e221c4c388d106dd060e0048ea1001a3a341c581832442016c0068e8d02fe02448de917f22e2366c457418380b60034746817f046208bc905405b80123a840068e8d0616016c75b838b03063a0c1938eaf108a22ba109c2b70c0625c20f5c60f0425060e0068e8d00b63adc18581b31ce605fc0b88223030622bc44389871136234445581e91cf6023c30a8e5100ce) (ReplayFast.packedGroup 6 0x218404e80c0a0d3192c49491950ac62c1c2919356929f2f745ec894f17a21aa433c9157107241a4980513fa66a2f4a834c77117ae2f645e886791c66158c58385230b1224a44559195124e23f4182913f0c9e14e483487a5013e0544397851325c61f4c1f68bd30a92120a89fc4d117a22c1c5e78077078e255c89f936380920f92834c7710c9e14e43d2872f09ae1f4c1e287b1085e2f04287838102bd253e4a78bd509ce20e49ad494f960e253c5e7807717ae2f742b1852317b2162449588f5124241a45ed935f8e7248ea834d06926b72e741318925217d41a65eb8bd9160e253c5e780770af62f742b185230b1224cc437935b09fe1414834815f23a3027c9b080bea0d3200c1c08809173a098c2ad91d1124a41a405f823f21754d6e3b88305160e253c5e7807712ae15ec9ad805f010601249af535b8ee22f5c1828b07129e2f3c03b89570af62f742b185230b1224ac47a935b26bd4d8612b8b9ca6bf11c423984450d4a19142f687a4a6b715ec4bc4957973a098c4928e8c929f15ec4a7895717a9253e5eb8bdd160e148c9ad8bdb10721ce49a4915d078a253a9aecbd301522e729adcbd717ba158c58385230b1224a48ca864f060a4d5a9acc3c509ad4d5e29c89ef13e21dc43d2872f09ae0f14217850707f61d5c73d920126ab11142ad4959822e25629a9c535106a165a9a8c0d3269f0d840a7534d8a464d245ee8695103a1c6a9a5c3550ff54d262af8739232f45d48cb84d6a68f06640ee5345813e12129a1c4d9232a24a42c4485390a6259a9a0c0f50ec54cee99d8818a67f043c016533d8cf21b8a99dc6af090d3f4e5e88bd91fa62f72139c61d0f49034613980d0a67317cc1f35337813e0fbc243526d8d6e121a445c51d0e72159c26d888b232a13ec93644098ed6147426187390ace45dc4bd897d121e465420484d6a66b10f424153338abe1ce4998c589232e136a997c10f01a14cb630a81aea657199436a532989d647e4156532786322442992c7b710294c8e425891aa64300240d982a6a63f17ac1f351e18352478298ad3150f094c763138414a59f24849679313078a4c6e39784eaa6331ce48bb5317824e489496b531589ee103a989c6270f194b5e495826ea59f23d44908627081e13dc3c552338f6e20423a6c74d102146b695a8480a34b10f4240518ba2ee2ec28b9c61d03c5266628687a4931f2c1c17082fb25ad263602683e69313118c2ad419183260644909498788e20394223802c92f30f145e78979082211d41f7844317a526063ba87a492ff0fe42174979979e0f1402485ef08220f9c1f683ef08ca126c5e9496b808a0124272406580ca144a4b2c72f12b719bc3e94959822200b24abc57307b247bc4a7c47308e217b422286a49297208c96743dd89920f7249ec57f22e524de4179232926b158c4c6413b82fa04ea41ec8231079226e2af889a926305fc8d2490d895624320c3c5e5030d23162e988c4907705f441d468382e61a0a112c5dd044906260be8188924b094c8d645db82ee176a2c6c5312315067e0b9819e84df15fc2c6426d82ee09b2135c17704d509a60bb826e83db05dc13441a382e6068a0d3c173034d06860b981a082eb05d40f641e982ea07a20f7c17503dd0f4e1dc83d287ab0ee41ea418582e20612241c5810905136e26184da89af130c26b458b8afe162a243c581090d12062c08480890b160424249139262244a436c93110d923e649888f8908725e442149199312246241fc989107d23964c488e49113262444449239312253a435c96510d521ee4c0887a819326040644921930225fa477c98f11dd23ee4c788fa8e472664391491193322442461c9991185228e4cc88a291a7234c4ad491f91a6252a475c8d311d5213e492884e90b7249442d410592b20412460c959118121de4ac88768b5f261c2d743f7930e0fda1b9c98706e524764c389568e4725ac39145af926a16ba48dc93d0b5d246649b85ae8a9b248c2a64917923e153248ac91d0a99244e490854c922324642a648ef9236153227ec91509f923b648b84fc90f7244c27e4871922213f21fbc8ed07ed213e47783f6820b21ec08240c990e20322007c84f001d211e423800e9087210c00753118c0206960b981a48b0f15fc2c351ef8a5a15cc8f7530f82c24c36084815aa2ef1dac8bb523982da48e21cfc4c9073d48a6020922883d705ec0f540ab82ea02aa1ebc17d07ad081617d8204a37b05f48de530b8c2a469a8bfc17d22fd0f8e1df83e287d30efc1f4472d899a1cb2068c4cf01a106be0bd81ae83f305f40fc44eb899213aa272c4c909c913a626484e8889b0f0c22643e5877e0f921f3c3bf07cd100e1e08402840305f410041fb82fa07ea0fec17d03f939ce0d98e729d2b002474a427d82fe09f296dc53325b54a2e1be928a81cf058c07352918f6e4a428fec77723f947460be91d0a30714cc8c152598ae220a492c53098f821efc365883d1cf61e82271c52f09c54c1e41187a6a54319bc1e2845925422f42982c09f26070e0c94552338afa1d541b092330f414c065ea84e78a5e139a96bd2d70249139e2bb84c901ea139a7e9c6a90cf23f4a97fc67922ad4a5635486792001139e3ac84e6a5272ec407f85858a4615fc2c28126a45f148c442917489c715f42648753245e138c3cf929301e617ac3dd929507cd)))) (q (q (ReplayFast.packedGroup 6 0x1cb298dc5cf257711243648498929f19542e9862d0cfe248e4918942915f0cb42ad422f9ce608bc95947f1808a020a08dc165023504462de876281a3044406847ef8122471a3f2ce73045e45da15cc6750fa5046e5838bd70a46046c2be82b9179e01dc3f7894f17a215842c3892b126623d4912886f254a2f5445784c9237e2f6c7398bb12606027c02f80bf0106094400980450092053c27587e50fd61fc42ad937d0e2d4a962b085871256489447a8929232a2c1c03b8523078e24dc20a841109ae2f6c950c4f90f06049a4a7c7ef17ae0ae45e7811b160e148c34a894f17aa1fd45ed826f179e2c1c03b8523125648944578e7317624c0c02f8083009211ca3fac82f255e1d4c0a087f4929f1a5458380770a46157c2c3892b11ea489449b8bdb1ce62ec4981809f269a18749ad8414926f157c4f789f10bfa24da3f7cbd705722f3c5838077023615f42918bd90fde2f442b08587125224ac8ca892111ea48944a78bd5237e2f6c4abc62712ad46fe29792af0ea6034c8ee8123078a25e627c8410929f15f41e393508fdf2f645eb82b9179e2c1c03b811b0afa148c4a78bd50fde2f6c313826f1256248447a922512af105420983c509f213dc091878501a64c6a3f7c94f17aa2c1c15c8bcf00ee2f5c4ab811b0afa148c4f789f104de14bc95787531256034c8ee88f5244a263c3f78978929f2c1c5eb82b9179e01dc5ec855f0b0e24ac49088f5244a41a44a78bdaa0d3148c3138415082613e427b812309aa1e123f7c57d00be020c022804908e611c40a785590fe21fbc95249ed8cde1b8a15cc11b26e62f5c15c8bd10ac22c1c2918589126621bc49592251252465449388fd237e19344f68bdb023627bc4f8936b086601c47398bb1022a41a421785032606027c0aa80bb25ee136c26c812125420b843c182d905ba453413a81ab257541a61fc935d20d10ae68df89ed17b6046c5eb89ef13e20ae45ea937b013e4d929bdc55f160e148c2c48929232a1a54326934d00e24dbc2195365a3122f4c5ce80a9103a3e029a6c55f160e148c2c4893310de02fc128934d26b70f1423951bf93da046c9b291bf26e54b0639792c0a37f2f5c5ec8b070a462f6c137892b124224a48ca892711fa15f44f789f126d64d6c30e86470c761eec8d6937b086213fc28185050ab64acc5d8838302be46fc40c937d8cca125422652b385ce4aca9bdcbd7160e148c5ed826f1256489403881d7038639cc5d89379822a0e0c3be82dca6b72f5c5ec8b070a462f6c137893310de24ac912935b08654dae5e885610afa2c1c291936aa6ef0fe424d536582364d949b9cbd526db14b493c536597ae2f64583852313da09bc4949195124e23f408d857d13de27c42af936526da191c31d87bb26de46b421884ff0a06156c21d844508862f4c9b9809f02aa12149bac6af10314dce5e98bd9173a1b549b8c6b701523df28d6c3ed0a0e0fe42ad8bd3087646b29b7c57d26d54db65eb855f0afa148c219936b878a4d469a884d8a6d31edc2ad536597ae2f64583852317b609bc499886f125648949adc07126b339cc5d891d126054bde2be9350a3170d843fd49ed823627bc4f8853925ee253e08d881b26b5046e5838bd70a462f742b1894f02362f442c48929125624cc455892111ea489443789ed17b6395c8c58bcf00ee39cc5d8838302be027c05d935717aa22bc2bb805f01060114024814f09ca13ac19c85030e5e1f5c3ed87ab08b2104440c83ef0d9e2f4a9abc3c72691462e5838bdd17ae158c2918589125624845ed8e57124e23f4326918b17aa13242969307a5ea4a4e8bb8bb10706057c04f90690efa144a8c5c563160e148c2c4893310de24ac4908929115627bc39c931926922ec41e283830866057c038809f017611643ed87d306721ec48e48bc093db2f5c5ee811b129e27b4980513f8ee24c1a4f6c64b0ac62c1c2918bd10b1224a48ca830513da2f3c1e384d70e5e251a4f6c3050c9627b4583506987da0fe489f49ed8a72158c2918589125246544f789f1128e1cbc26b83c5085e14344a5494790461e8215ac72f26b1046e2bd894f17ae2f742b18b070a4627bc4f88589125224ac455892102362f544a38bdb1cae27b415c8bcf00ee22bc02f8083008a01240a784eb08e60ce439782b4857315ec32683d90a5a0ae4219504f888e11c24f6cbdb17ae2f742b18b070a4616244959225124227b45e7807702be0e0c5d88e7381fe0b9c0934e578a0a045497a918a915f2f5474a8e73115e03d44468e5710ee031401f80da93db2f6c58391ef0e5e45dc4c3d3031761251e4a7811b260117f658382e105f64a4a15cc39b00fe01f44c3411b97ae2f742b18b070a46162449488ab0af6046c5ed873926664d2406983c5029e11cc19c82b58cde1f6a08dc563160e148c2c4893310de249c47e857b0c960c1408d809f056a2f3c03b80bf04a20ae402f8083009211c421d844317a60f2e1f78482857306cc0f142b5860a192c2b18b070a46162449491950af64d5a08dc3050c961e042618563160e148c2c4893310de24a48ca892b089e1b5c4f69069179e01dc41187a10e5e135c26d83cb079a4d94291857f22a243cc203811b10f617f43158943128e2224460818705da40f415a82b9036a0a3c82753679232250a9b2c9ed1ce606cc7288187173a078c44780a104a2) (q (ReplayFast.packedGroup 6 0x10549508410a39713e4093498f960e0ad45e78527131e2f6c0b28bd726ae472c2bd8bd0a3972c1c15a8bcf0a4e160c968498f8ace2c1c15a8bcf0a4e1f840c4864b02ca2f5c2c48305131e24a43d0857b232a1cbc9378bd0931f06243258567160e0ad45e785270fc21624182892912561e84455898f0e5e4d723f5c55908ed0ad615a93730312046c25a82b50afa2f5c583852309622f442b08589125246543f087eb2396136a949c1ab0efe186a3f5d2f7056b062408d84b517ae2c1c29184b117a215842c4892b12421f845ee87eb0aa615dc5ea82b517b64c641678bb0856b062432687e10a720ad23f5cbdd0312046c25a8bd7160e148c2588bd10ac216244958921124e23f43f58bdb1cae4b845ea84c90a5a4bbc94952e18312046c25a8bd7160e148c96847eb97ba1fac98052b58eea1e9a3f5c189023612d45eb8b070a4612c45e885610b1224a4455892b0c9a1f844c7830501a61e84397935a8fc3062408d8b070b2a2f5c291826f125648949708bd5256a20bc5ed9307179e01dc7398bb1260603d42bb84c9029e1f843f5855b09d6123423084b6a60f4ad49709372a56b046c2ca92e117aa15dc5838bd70a4609bc495922512420624387870917ba4c1c5e78077256a2f6c72b8e7317621df41c180f505e6053c8f082d9050e0a2c0f184eb263b0124041530797ba4b845ea84c902362c1c2ca8bd70a4609bc4958921124e23f40c484b10a5a2f4495a8bdb1cae4c1a5e9ce73094e2ec45e9930307de027c208848325eb0f1421d8476a5c3062440e811b160e16545eb852304de24ac49081890dee2f749708553256a2f6c98c8bb125db1df41c18818a5c32f7408d8b070b2a2f5c29192b517b64b4699980d326f54ad64118188931f2c1c28e9225113a263c96884daa54f0d543de92b4a35b017c041498787021dca3d1c759060a1e8a3b9c7c3102506260b28188856b1dc49b5418997b2046c58381890afa0ad45e784bd097e01dc22192a717b61dcc4c384ff26d1261e2be89ef13e20c143aa87a10f4618e432285090f76156a3b9cbd9056a2c1c5e78077254e1dcc5ed42b583122c1c5eb8523056a46b42968bd504de24a48ca8986a56b1fe43fb855b0bda198435349878f6e261a8d6c2b503122c1c8d68bd6a54f2f5c583852304de24cc437892b244a4d628d6c52304de24a48ca87b725da261e2be85230abe0d8495387f6856b06245838bd70a462f64137892b126648944378987056a01c440d935917b5261e5eb811b160e148c137892b244a24844949195031215f427f85390a5a2f6c5ea87b70abe156c1b092b5097646b44c38bb101fe0b9c8bb84d502494ad62be84630ff64a9e0a791d18e5e4a9a15acbd702362c1c291826f125648944908929031215f415a84bb17a20fe42b0877317b61edc8d68bb101fe0b9c8bb92b3024a1cbc30e80d3086a47cc1e2898717a946b698183830efa2f062498818930f46542be93508ee7206c0c442b597ae046c583852304de24b44b18929232a249c47e81890afa2f642518bd30f6e46b415a843507b22f542af936e856b187495a93610dc906265838bd70a462f6408d8bdd0ac616244958933244a21bc3b984bb17a21aa425f867903120ad48e88ed3085a10ac5e08bdb1ce6261a5e0cbd70ac617f49c042b58cf22f5c58385230ac616244958921056a14e42968bdb17aa4ccc98c811f17620bcc87b42b597ae19e471d8b070a46158c2c4892b12420ad45ed8e5725ea45dc971877d17610ad60388bd70ac60ad4980418997ba2f643b98bd10cf2046c25f84bb07f22f5c58385230ac6162449488ab11f627bc41c85390c9e1dc497085fd0f4a1cbc3e987db0f561ec419c8bc123920e048fb833106660a3c0c4826303b54b863b8864f0a7219e40388435078a11742a487d30e5e466e18287a48ee72f5c583852302362f742b18589126621bc5ec857b26ca2f3c25e807708864744970877309fe1404282855b20d31284406815e8ee72f5c58385230ac616245e78077125623d43b98bd501ea139c2728bdb078a4c723b9cb07179e01dc5eb85230ac61624495922511ea2484494919520d22f6c2fe877309b6048c39784f927061e823b9cbd70ac62c1c5e780770a46162449588f5124248948348bdb0bfa24cc43791d1125222ac06987730c3a105426a935a8ee74dac28489ef13e24dac3d0850d0ee6466c73d52e182362f645eb8b070a462f742b18589126621bc9b284bd179e01dc8e884430af620e42738bd525c213fc282855b1006057a970c77117ae158c5838bcf00ee17f429185891256489447a8929232a4b8426d81230e5e13e43d293838c3a104a970cb0701a61dc45eb8563179e01dc2fe857b0a46162449588f5125222ac0a792d50e5e13549705365a6ca2f5429680f507354dfe27d8788a6cb2f5c583852317ba158c2c48929232a4d949bf933309b62f6c39783050c9e1e829bfc57b17ae2c1c29185630b1224a445580d326fe4dec5ed83050c9e4e063b887a6a6f72f5c58385230ac6162449488ab26f50ad6182864f056a14343d3537f81a615ec2b1853917b64dee39c935a856b2c1c291858912524654182864f0f420ad421a536b860a1e9a9b2c57b17ae2c1c2918bdd0ac6162449488ab232a20e429c83050c9e1dc43d2872f09b64d76069935ba5aa053a9a6c77904ea) (ReplayFast.packedGroup 6 0x1f0440c53f5a3ae217a9f9c215237a087a9f6c52127d94fc60269212a7df01dc2c253ed8a3614a45c253eb8aca136a9f4c4290836144a9f3c60d0c16144a9f2c55f09b54f8e28b851d0a322d9a9f0cb890a46360a9efc4a308e14f760c2820d841a0d0a9edd22d22d94f6607f8124a7af0f1c26c53d58f1211e42c453d38a522484912878b09f604929e8c4ad0b394f3e0f985cea79b146c9e5c7390ace2ec2938c0ff24e14f26259859ca78f14cc2cd4f3991561f5c19c814a9db3058c0a54e479db2391c05c8f3885f3020417c810d23310f7e1ef80f3073d4eb69d6842ea78b255433f53c3a3da05d29e0c7390f114c263b888132612205a9dfc01301054ef63578814a777024401653b98c3a094437353b784ae02fa9dac49309794ece9b3862ea7631cbc4909176a75f22dc43e52e5a5ca20429d6c049242549369c7835b0afa20843db87f90bda0ddc8c28333249a19740be850924d24eae1e1855aa75317d43b1400f923e003a9d3d31908f245d29d2c93310de02fa9d1c30126f54e863aa938ea73f1ce43f2539d8eae19143d0539b8a22057a9ccc0770c4e08ba9cbc55b06664e56336809503f94e4e397938ea7230644156538f90421edc2be835b0fed4e362f6938b8cba173a956c82725594e2648d88cf07a54e1e3e18330a70b060c0935383810e02728e7c373239d4dee32787a6a6ef058c08d5373a2ce23ac448536f8c961e82939c6d30da2173a7ffc5ef07cd27c6056815882373ffc93989f1023614dc084830302694dae2f983e2a6cb111c23b5361a3aa16229afc303026127c64f8811b0a6203ac939886513e2046c2bb853101d647cc93987e0a6bb1f0c40c5215894e485296ac3f909311a3e4ca91d50b151a163478684a5a310f4488524f8be60fa25eec3ef23492f6629e864b06121e9a4f8cfff13e12f5e2af8517078e4d0a5eac3e90bde11d25e8c067035d27c692789f0979f1edc3f949f197b24b445e78bd717aa157c28b8bdd25aa2f441e38589125246544f884d6a5ab2f749398bd917ae2f542af85170b1224a445589f117ba4b549adc57b02954d663f587faa6971ef49a548bf86c222fa4a5c77112952f667ff8bd9249f49cc927535790361edc5edc77110212f669398bd725a22f3c5ec8bd50abe145c08d8bdd0b0e24ac490935717b6189c39c933325de1e34069807105c204c29abd2730236042429e8fff061204d29a8c5070ab54c1e24380b70dc94c0613d872ca5e319142e752ef91ea24849af52e988861282968c11b01024b42969c2a51c960ab2968c11b01d2046c29d9273021204ca952c90112594a360848138a4e7058408d523787f212ea7ffc0e902353f4e1e2872f23b93e2640f92e89caf182436a48a7878e159445384d89763486426d495780ee255a583d22d0b1125ae069924e917f1edc3fd47f586c20ad62be814c82370ad41b0857d023605323b0d2d30fa50ad608d8b07056a145428e85230a522f545eb8bdb0aee22fa15acbdd02362c1c15a8bd5099215dc3fa8f891cae3f4c5eb852b0d5a46ac2cd84b30e1e2f6c38492ef0fca2ec42bb80f505e647cc272876107ce47e44b581e29fa7395c5e785630b1224a449588ab11ea48942738bdb0aee046c58380f525424bc272bc11b1cad3e263fa82b517aa2f7408d8b0700ee2f3c72bc5fd17ae158c2c489291156158c2968577023603d48f9872f25e12f4e05781588feb2c1c15a8bd509ce2f6c3fa8bd917ba03d45e987e51762046c93a4bd38aee132439792ef09d614ac29683c517ae2f3c2b185890c4e24ac4f7c8f508291fd607a8bd90aee2f7408d8b0700ee2f3c296839b23e62f4435486791f12047c3f08fd2856b2f7415a89ef023627c45e9857123562f6c08d87f5160d2f4e5ee82b517a62f3c4f8856702362f5c2c48929232a135c26d83c701a62f442bd814897a727c42b3811b0bfa2f5c2c48929232a22ac26d80d325aa046c0a34b9d89564dda4f8c72f0e722f6c492c64b124927be2b3811b160e01dc5e785fd17ae1624495892113de2f6c98c8e5724e62ec24f7c64d0a72251e182913e924b0c144a345fd896a15c42998598856b2f7408d8b07056a17f45ed87390feb1f9493a8bb08bfb17f408d88d08bfb0ad45ee856702362c1c5eb85890bfa24a44958933232a22ac47a922510de1fd43978937179e263c30e833f0a0a056404f8b9d124a02fa4c7c4150826135491b49378a72193c19f47f58ace136c96a854981a6051a271c45f0a921f4a15ac2b517ae15c45ec8bdd02362c1c03b8bcf25b62f4433c86a909c62f6c39c8fff0fc23f4c08f82e71f122ec414892e08fc30a7414b814a89c7046c29988be856b2f742b3811b160e160c2c4892b12420ad45ed883926664c6408f8bb105e63f5a15acb070ace1624494919500ee2f3c08d85390c9e0c143b88b9d04c61e944928fb50e5e047c26d411b931e046c5ea81898afa03d49a7411ba5a2138c5ed898f0afa2c1c15a8bcf0a4e01dc0c4811b0abe1624952892712562f4447e88f5244a1a545e944e3931e0ad43f0818913de27c449b8bd50fea4a342714937931e2c1c15a8bcf00ee062449b92d0a5c304543be838305b1263e5ee898f25a305945eb498f931e2f5458382b5179e01dc2738bdb01ea149c2b185891256489447a8929115615dc0a792d52543149c39784eb078a))) (q (ReplayFast.packedGroup 6 0x55268fc84eaaa8f05e415255458ff60f7629683dcaa8715f407a875f26515506337872f0ff554fe4b188daaa7b0954580551daa3a0f92a9dc3912506150aa9cc6b72a6a214c37155378d6e54d4429933caa6b1adc9ff5533a5060e52459c533095222ca4b0c9610f1554a6a9490c4aa4b54947da5531872e4a8e95182c0aa5f0cec9f0952da5060e62a95c26505553f0e8648fc30b2a42f2a94cfbf0b2a42e2a93d5271fb919ce33b86731231549e89085952225549684c8595213913962b8852b09c9548e29482e90f15548631a864124014ee60ec93b903bd541e0749506aa3f0d74a8ec0f1028d546e0c681d8aa330f042658512aa2f517c29893392a09545687790f708b23c42a89c44b012d54460bf817b05b5543e2f59212aa1b421c86983152229542e261856511dd1e1e3c384ef0f19537628d94dcaa130ab4152872704f9541e040935eaa0b03ac8f255038aee0d3c07a814aaa0314cc2548598a98b15a41e39218a8ff14042cc53d78aca4f5a9fec113019600b29f0c56927f91f9629487e4845f14a411748a78a32229a989c51f26254d2633194c4a56717640c24e73a7da4f823d1c51726911c8e29492b2898f14a473944c58a5e1e8a064c4c701910fde262872287770eec1fb484f8776213a3edc5f30fb551d62259474a50b15f4a3f41f9812207e2827c57b209d482e1bf92848cf70df433d418782e2061a112c03d04491ca639485c30b7a1b543958818857f145c2af934282db05b415f416982d2482a8fec27923f9509624f849d08025092a7fc161029553f62c394fb925a258c37354f984c220ac1d854f78ef61ddc9008d9f10291d162648744a50b0d3c94254f5899215dc9bec55b01264df2432c16110c953ce15682a50e4e1d8aa78c077276d53be1df857709cb03d427254ed887a0f2aa75c4cb078214f4a74c7710a25539e19d93fca9cb538c50c836d147d538e1b483671425281e291851d15cd27de4fb8679140d517e2bb945ea5930efc1e192c8a3bb14ac2b591dca9c31ce48b054df877e517aa6ec7390ec1536e04094d6a29b453485b86db229d53664ec862713795156a2a8af0a9af0efc1e0853b08695356a338216a2f314ec1df83c10c9a45e2a69c57d0786132ca68c7bd0ab5517e298945ea99f1edc1e184cb23451a561df83c30af21a5423b54cd87860f0490854cb8a5e53262bb84e4a98f14bc272410d8a7a132c1e08775021a144aa62c2070d4d530e54c83c715395306174942aa97f0d34a5ec18d054d52ee4118bdaa5e351ec351865f10211d862b3876109b525fe255897e8fb713841f447d58c724bc22a1c7d50a861f6a15fc571057d4cce2909332945b28b451785cea9730a3419854b782fe05f419a54b58e5a173a740c1731d0152ce0628033109b1c7c426405b80b609a2a58d29b22e90b26164834aa95f1c7c13454ad923a25021f5c0d907d60d2aa55c85b111d19f644889550cf94f0e32c823927850a061408330a953195433f54a78f261d8aa52d1a129314c9e18b9326a947147c68854a180aa525aa4fc0550349527632c8174a82f176436e85fb282e0612a4dc6dd0bf618b2a4cc059048a525e30181a2a92b1b5ca3d54938d1a173aa48c0590c02068aa47c09122fd52362c5826f0a8213b4241548b923e226215fc5370b350af615f84fb0579522601a916687af198c10383d6a90f177ca4191d90cfd52162fd85d9282e520a902c65d0c2a1bb490254838076459aa40c08b044205d2a3fc355029951f635b8484a8f7197435154798a5e15d43a991dca8ef1b341ff8498a8eb02b404b5473884e17ac02483e8a8e3179c2f6879ea8df147ca17546d8a3e09baa35c067286951a62bd814ea8cf087c0fd54658c8a1e92a31c0490bd6109c1f354618cc617c410586a6a8bf03ac27254318a4250c4137545d92c624b2a18d4311259516e2028650a8b30ab4a2bc0cd04f94f5629093d49d971edc765526790421edc933545595ea189c55f4ee1807e010c01d8ee0a8a723248eb9166a8a30c5483e544f90de24caa26c17902fa405295bd2b70b1100a6014802b24d12f4630a8bd0a89715ac295859aa893058c0a654478a421622a22c815102e1dec90054438ac21622a20c0af015a00b2a1fc52300ee09bc9138e7292932524316543d8e36124c389543ba6ce18b2a1cc5bf0b8a1b52a1bc5b30da950d60d7877b0c2a2062960c57723b91d363fc874d0fed49ae4909225258148fe290926b247d0e6e29691ef07361cbc0699270a86705cc0bb82c2a863258c371542f8ac61622a16c87701b550ae2948124a73314a49cc52c18a5245dc9608124a4e31dac93854298aa60ccaa13d17d02be143c089849b284b112c01654238cc211323a6c7b70d0a1d32a10d269102d507e2bb8148a83b1ec43eb4547a822483221fc547087a10fc487891b00ae213aa0dd0bf01723cba1dac349076950668b394178c5a505648f8890a827156423754118a0a143c21a53478c3a4d1aa07c5d922ce46840d153318abe4cc2a06c163280d2c1e2af8517160d502e0cc82c4a8131e2416b87daa80f15f41ad814aa80b15e435087f8a807216c4a45401892612ea9ffc43d09091a5e34b87f8a67f044c99f52658aa6499290cc73924314f262b693c8a7fb19e43d887d8a5b314cc96c5219a432135a9fdc34902954fe63b593cca7ef) (q (ReplayFast.packedGroup 6 0x4902b05c365072d5826375935cac0f1b3cafa49019202580ab02c3c72c054c562b283c70c4e4c52abec3032af9580e28d856509ad1a163db8684abcf579c2ad5601878e32d2affcf051d2202cc7ab55fd84b23192afdc35d023557e61a9814eabef1bdcafac77d06fe4d72af8c57d2be14c5629293148d2f0d8c34b55f3a5060e42886c3c7221957c61aa814eabdf19bc22f55ed8ad23b32af5c75d0e9e173aaf4c3610ff1165e29984a90b2d4c5626b890b232a23dc4be9314a37746ec3c455e78f86554caf2c3332bc719b422655e184b20e62aefc2531631577613894be918f15c446345ad813e16b2aedc61d0e4557662848810a43714ac90d55d7872e4a7ca6055398a660fe42548430aa53065c10b48b9878222e2271c8fb1156138a9d6c2572a713f4e17991e09167098ca94478d89520fe429993ad1165103e49088f50f1a3f4c20755d584b231b2ae9c2591ac5574646c8396ab9f21ac05f55cd8c3a077aae5c35d2af9231e41486cf095a4f444638596ab2301dcac855c98efa2042ae3c8010ab504ee8e0813aab8b211c43b80d8ab871dac1728788a3d3179c32848bb85d2248491288bb0e4645dca60837105820b1438f80c523d11ff66018255174d1a161b0857d103a1fe434287fca3d309a48f48e80ab83154c0a755bf855a17b4a79521784ca485aadec7390fad4b960c6811a8ffb1edc1b0857d103a1ff497291da8eb71d6c34e87faab77189c37246978f6e207434b559dab3e156a480c901121525664ac959cab73155425055b7835e0ffc30a84a0ab1716c4ac555b58b6e16fc32855b383b207ac0f155b1878e44f2ad7c4a10dee126aad6c2070d5156ae3768810ab530f1c5a355a780ee39b2ad2c18d28b3516415355a381ea56862bb814eab3f0254100559d87fa1d12acdc17902fa0852410c8212aa956663139150a69f20b49a755978126113298fc421263d49ee28d927aab2b1f0c1995593891a156a330c5ef0cc21a8aac8c5252475563e02185e526e60f52ac6c6630d45562e2dd86a2ab13198c10055878a06141416c558587fa01f421a55838b66170c3b155818a3614a45c3557f841e1aa2abec18d055955ee0ed954b03c5559eab99566aa9315dc14d9548aaf31df440b5577a13a43e436e90f4aaeb063410b55738b6a170c35155718d5e4cf2ab7c51b0a4a354aab6c0a927fd245639793ea913b227448a556b83e20ccaab4c5772a93479caa455678bda1d8aab1c401094155563db87f8929315dc2ad40578bfe015c427c84f1291550e2bb84eaaa0f06440ee550581523e02a03c6870b9d4d9e415934f86ee0eca1d7c2fd075d4b9e36787b725ce2042938c7af26cd151e2a38b071a7203a49878561070632343b585210b1224ac490816124a63504a82878905c22194a8385311a2a465c6994b07821248322a3c5471a722d6c5838d1500ee49c469980f51a2a01dc938934ea7270d84aa152718a4215842c4892b244a23d48cb83c7131e10443c184f90b092c1e2a38d390a422d6c5838c8d05ce49c4069938ea4e314842b08589125624848bb872f23ce34cc9d39270960f151c69c85610a4216244949195160e034c07a8d3324f64fac6a0872f0afa0d8433d8cd3022a113c1c1815f0efa1edc40c87fb28024df48de8deb1c4e0c3c70e4b078a8e2c1c9a7cd330aee046c1ae814e960f151c58392719a822ec62be934e960f1e042a387c910721ce426881151a7214842b08b5b089e16243d18929125624cc1e288ab124221bc999811b06ba2c1c3c487870eca13ec30e858500e20e0c40b84332802057a583c7c90f020b8408f818d29e60ab415285b30bda09c466987b10fa61164060825129a9151e0738547160e2e3465e8d5b0a520b9c93880d301ce32f43b580f52aaa36046c5856527262ec2938c0e7197a1dac0b194071b165314ab18d80960f49c4ab38b0701ea55a2938d567160e49c2ab3c357160e559c0b1814b0aee55a65c3943f1aa9559e0b180e7196e558e2bb955d86ae052a583c0e72aba034c5eb8b69160e326aaaec5210ac2039c0b194072aba558c8cb8739287e2e52ab1c0e702c6501caae8d63274e2da2aaec4d10a421584aae87391989151e2a38b8d2ac63604ab2c0f502c6507aab1c0e7197a1dac17385290aca4e44069955517624e4c6c5539186ae3f3e0b181468a8f3f3c2a3927101a6148407a8b8705ce4e3e07f93daa4e3039c07a8cb68a8f3f3c938872f01ce479c5c38cb706ae03fc173872f23ce1584227916d0b0a24ac038892105fa1c8c156861d0322151a7e7d2710e721cbc7e780d327224e3c5ca8b0785ce03fc583539181ce4e3c6624fcf86ae49c439c80e702c6501c6628b9505ce03fc268872f089e2c1c26a82fd27223f3a938c0e72ac65594073816306ae052c06980f5170e32dc1739270aacb15dc5c39565196d558e29085612ac6503406984db232a24a4a21556381ce558c5ca8cc52acb45dc4c191d522d9558e290856102c61624494919524f6034cab0c357028d48de21a92370865541639c95050a6234caa82c72f0e725414699555f8bde4fc2aaeccb71936465e1e39196aab7127425083f9097d55662f69557a8f64fdc351555581a603d49e68d80aaa71f0c8e08332aaa3250c316554f80ee4a82aa6c3c509d54ca699491f284bb09741d753298a5a4ca2aa5c063035d) (ReplayFast.packedGroup 6 0xe52b88c4cd0a250c1e08480e9060e0de28e9c1152d8520c629a883123a55c3e28f970d8dce259c8ea826eae1703fc1738124ae1337fc4048e06ae0f0d8c1315705a7362062968d44325a2249a9c4c3b9271146d68da86828b571dc440b405b8b4616ac02d9166ae0710841f14fa99f563f64186831f1f51169644f91d7116216927d5c30d062a3eaab80c65703dd47668ec9166a94b52948b356ff9f8a3cf405a8eeeadfb1b6ca54542da85a2232b7dc71f04d95be62f1803f22cd5b8615996e091332264450912f834600140ba4fe7a25e3f9c2ca9138adef0b8c93b53d985c64f62925c52724955bd61ac9448ade7034c3b0483390664f4206cc0c501b15bc6b779237097d5bbe29c8535097d5bb622484a0add7007401180b0add31164a4352b78a424adab73c93d289f513c05e56e58f864a24221850908ea124c9ae56e387021dcc8c285110fde057ab70d2072446527c2d4826c83d307a443a81a08f0b1484313858708f21e12b6fd0c10f064322b6ed0bf0dba4542b6dcfc110123f12b07c57b0886129cb0756d98f6e207416748e58bae3a041e988e511295b5e2f2888922cd5b560488200ada7017c04196d1802602c2b67c25918355b361c095e78f86579ab65d37d273513c627884f908255b263e191f70fde0ccaa5cc29f297150d6a1a946b2abb044c0af411d8a4e13e408e84129f1715dc07a955c9de314841374ee18a520ba43c44edf8d9e1edca5d49ed80b208ac0d145419dc2150476f80411de1150601c803d1f1513b612c89ec890325744b388fd23aa162c137854109da1202968c5810ac24b425e7c575179d13ce1b5875088fb13cc23e88eead8f1df440c56c5864e1df4100866b10215b0e0b2815aad831f0c40856bf8062174c22c96bd881a0f4ab3cc32922fd54ee2de81aea4ef0d9c93b4fbf870a1f245d08ba90d52098c33c82591f7d4ea612c929b0b154c561aa9314a72f09645d453158f7a4e5a154d3a905514a0698a851b0e72159c76689911242570c93a8b9885f3046c5d0856925022e9439c82f912fa22ac7669315a59a2e6a940cba10cf21b5c3e486a90f024a045cc93150e5e03bc90d883920014c5608d82e50cf24b345cd833b06ce0964a9d42f98e72146cae1931517320be45cf52958dae1f2429a88250b3615b494a8ba0ab3f15ec35083630ff555be2b1858aa7cb145c9f253d78a2e59e2980c77926014676290956e8cc3119433049458a324f5a336c66d2b3d15161668329128a4674100443f8a8a10fa8dfc575237d49ae173926a931f149c4c752cf8a4a4b3a977c51925dd4a9e2be92a6881303fc204439b85ce0e6a9cfc51b273d4c264119308a9cf15a4a7356bba2ea3562b5cc0712d6f193c21a4bd98ee2208c5ec5629ac5224cab5ac69908ed5ace1a99468ad63147c28b8d48ad5f0bec3d256ad81060782916d22d22dd5aae9138122ad530f0c1df8476ad4f3b6c05c8f52ad4b1f0c9d5847508e217bc91e56a38e5e226aab1d1d5285d492622195628f8f158c2af8d868d931f1c3649248ad43148ca1752498886129c9a89248ad3f27d4137569d81e2053ab4dd0ef081a43d2aa0d6032a821172b4cc0b31d7d5a5e17981e2ad2b027c1e55693809e0fa2b48c447012d5a3e350821c8d131a243a785cf0eba1a22b46c25904a630aa9d5c4cb27555a2e1298b9aa7534ea415255f981a657e2b44c6270dc15a1e23b8473088612f2ad5c7032b555a163678838aa8f05fcaa3568388861272b40c6a10ff552ce8ba94b2acff0d74a34567d8f6259ee2b1942f10821f62b3cc55f09ad59de26784cd04f959d62219351094159ce26a8cbaace309645dd566f86c225c2b36c64d085d4c5e03b9316acd71484313826f125658ac9675669a22a1f348ab56678d5e1b8ab32c0d3057d598e4728942acb315dcb2c565d8af65962068c0e301a148ee03b923a93db110c251965d08ea1abc4f656618af61a7c10f85f708ed553e07a954eacbf03d4275565d8886128c96a565b80ee02faa3bd477247b173c8cf923cacb303d48fa56578c4e53f24b8c7b7103a25c2a7bd4f7102522964528932922b05fc0bc82a5054e034c48a56558bde484ab29c03523d3177c8b348498bbe061234dc84923d21a6c3f9565185ca0ba459b564fa58649023edc04d0fb55936a9e8b10ac970fbca369649924e23f48d25361a6c22372344d34d0d121feaad4d5a91685591e0bf817b05bd5916a2e86e4ac870bcc5e856419ff620247f05375a6ea4692b1fc17f02fa0cbab1ed20b194558ee1f7841090a71adc429498393064754b0e56398d6e0932936c3ef24d958de3858838a783146c9e056358e724c52a62c525298958ce28d85670e72570c16b8ecc97ab2f5423855d584a65752959d2b323424c427f1c1d31fc558c62b3962f8e723b32b16c253017d571602095c4ac57034c9e9562991be0e52b13c2590729169613485a522cd589619c8146ac4717948b35621869e052ab0fc0d3279924061e3890117b95876290942ea4f7159c93d561b87b2517ab0cc3530299585e2b38eccaa670cec3d895330fad51fe2b684a528fe4922b0ac9f5285d584e46e91d528d925661ef895901ed58462bd814cac1f1a6423a55f7864e57dc41c48538dca214c2435299a5322612b06c82927914dfe278937e891f123c289440f8c4e1494490840f09ee))))) (q (q (q (ReplayFast.packedGroup 6 0x157cb0c8c9b0f6e2064357961b013e02fc038814f01a653049e984d909f218741e284870866124c657561b8cce33141b0816b191a31f466192f316720ba42be815f01f250ac069814eac334c5cb2d80f92361561633381891989554603b80c0a83f296c65e8667198a45d4a368cb726da326a979c667198a398e0b09252994f05841834c7d8cce331440d8667198a1d543db91da94b7199c6628a5786c2059415a46678cce059452b816b14b65bd463e87c91072261a52bca5b1986295c17085030eca554465e961b0a4224ac49093c10f124bcc65b4c1b81ea479252dc30514af398c59c96f518fa1f240b58c8d069e554465e961b0a4624ac4908a57198620e417490e51776241484e9625130e081c3b290f70f9a1e2252bd551197a586c499886f1256489449491951cc62ce4291856302d6323452d8a5709ce32dc3b889051836329c069933109b2507c39780fb01fa062c64d965b17ae01dc1e680a1239e0302653cbbb031a139c65b9551197a586c49491951cc62ce429185632dea31f41a78a5914ba5acc15682a5194e1cbc13b93d7232e0f1464d85390c9e561491b807f2c4a07c445c5585ab0a10d403f842f005a12ec0f89474aaa30594333541f8246136c03b872f0316326a731c1610ccf1f240b58c8d0cce398c6618839283e3f5c1748b39021224040389618a83f1f240b586671cc620e46618cbd2c3624ac4908929232a5bd463e82e117765b3c6538ffb2a060c0c0c684bf196e2ce47cc840524f6035c39c87a327825b5c3c383cf0ed25542731c3052dea31f492297370cce32f4b0d8929232a14440848b391cc601dc64d864f0316504439783c527ae32dc270941e9cc705ac64696f518fa397c1c08e63069e0e1c73057378cce32f4b0d892b244a5bd463e80712c3203e40848b390a46048c069834f028d58660b58c8d0cce32f4b0d893310de056404f8905017d199e2b896f518fa58645dd444d8cce1132ae8d2252ba1586e2b1942f22ea24f42c38523196e329c64d961b16715bd60b58c8d2e825bd40b58c8d06761ec40b28161197a2ce42b185230b1224a449988ab11be1f641ca866f04a259c41ae818d043d5bd6b7a8cc32e6e234465e5737adea330c2738cb70ace05ac646833b0a2e162449988df2e6e5d061b48c1aae6f05ac646890507295bd60b58c8d06761ec4b7a8b390a6e32f4422872f0e725cdab7ac16b191a0ba4b9f8cb70e72585c4cb88df02d65bd4646573f8aee5cf607a8148adeb5c7460d416b86ae05ac662857d289105ae1bd83572e7632dc0b1815b0a2203e40b48cbd02d62ce4a2481470af6034c99996f519855cee2bb9448ae7314e497156f5997a329c8b6892b244a148c06993db02460b840388077193614e40c5864f03ee48da0b5c0e902d6051c1ac8bba86f315ecb7a4107820e0de2b9bd25b196d4d662bc86a126b15b3e2bd9618a85350a40a656bd82fe05ec16a56758bae5af2b12c7c307020ccaad5c00b000a0acc136912f8b520692747c6030cb208e48974683a40e47b474785a70d0554960b08158a81339447bd4ed59daa457c20691489ca339442068f76a7a341fc2068e82a79b0e04948535f8bce1a8a96cc25929f6162a95fd12320f608e482b52b98af659d294ac33b2e254a061819199810246625e9c10b17a548e695f8588a3bf1d548d5c30526dd3f9e1b482f89fcb0cec5e54fbf9fca1b647f34fbd803e00940584ba7888e02c25d1c17f02fa0cda4b5c10910ca0744099490b86ba098a484c5650a3619e439c93cd2812034cb1248538152214a482c2532d9d14de29b80e906062192480c0e926bd23de77380b31cb9229e8ef809c906f04240ac48358e1e098a17cc2f9174d167e29393d8881f0df448442f982ca167c5d482f902d2046c13182591f890be6207856d05f2232c5d542f98b3e2ea420792db173e0be45808627105a046c174826300ee096472e952503ae3ef22cfd60d081f103c414840f0b3e2eac419c5712355167ea258ba51742103c96c8b9f078e0be4580851d10662eb439c9605120a242c47e88f7106e154c41a859f0a06204435786cf17ba2e8a41ac4ad106920dea258ba51742103c96c8b9f078e0be4580851d27a220d65d180772c7520ce20792d9173e512c5d28ba10ade4ae441987b70b3a140c5d188112b561abc3f9872f1201103e5d082f916022ea42078bab106a2eb42b7881f28964f1c5d28b9f0c4e01dc4b588a6906b2ea45d087c90cf21aa47df9001105a046a207cba9174217e45d686a90cf25cdc08d883720010be617c8bab081e20d40b6440f85f22eac2fc8bad252a2ea217cc5710a6e166c40f973924722e645d485370b3620b408d82e5175a0be494092db174a2e7c20792cd04b223645cd833b06ce0e42b9cc5370ae220a42cd57378bf23efc5d6573581a65032b99c0432e634dcc1e9572faad600b29a5c5790d424d2ab31c0330baa103426a83d52cc618bab96c035293e5cae8d09166ae53177ca4146c1845a1b02b93c7b70afa0594921881f09fe140c282881126fa05629fec15b02ba03c49fe814d012250a2ab1d56313295c961ab816324ca5122b91c51f26c34d841ca572182c24b32b8fc2e506d60e4ab8ec33b06d20e4a9aad3550b9d5c6e29a97198ae205942cd51d38706474ab8bc16524855c562b1852326c25bdab89c25506d2) (q (ReplayFast.packedGroup 6 0x283e3a987f6917722ec46c4855a53e492a427c0770a4e0b8c3dcd5d1024d1d3e19c87f88d371edc34d44c58e9e1ee2203c3c721690c1e1838c07045e474c5df4307845e2efc4278307081e2f32183c307162a148c203811b109e1314605826f126621bc49388a3045e2efc08a8bad04aa0bec3ba83690706057c16e8263013e0664b2d8dff049e2fac35b853925c62fe2427c22f177e213c19b8bcc909f30345d6840702360da41838b1505d2148c129969f072d101e11780e7177d08be1838b15045e301c291884f181a139c60091751266237c1828855126e1cbc99880d32722046c17184c5080d282e038923690ab08bc603884f181a139c6009175125648942af8307162a03fc5f593ef246a0b8c069811b26ee5582427c307162a08bc60380ff287e2fac4278c01073614b45f9916d125615dc935484f860e2c541178c07287e2fac173876b0a4615fc07f8a0f1416130c268855f22ea48bc493892b126601c403988b7121e248491288df07da45dc391942b0e7617fc0698855179a4e4408d836705820e4c1cb932704b250ec220884e90ab0c1c58a82e701fe24ac49087230c3a249c45b876b0f020d3c3e183812c4a0cc4b7182650586066442a8435086e23b4b648511241a20e438784b12a0d23b60ae970502c61bdc41c48558702140c28287e1ad92057a117c165045d101e60584f3175908be1838b151166303417385290ed603fc0b5924b273201dc42a8c0b045e1f845d988ed07de2fe42568406976720a46e547e190523732203c6ad080a0fb42038e671fda4d8c02491ad23510c1e1838b0702350c1eb9087e10a6e301c8ba893311be29745df8bcd06ce05845d68253072e0c1c1728c0c94bb0e0c98747e1980203ae2bb80eb24b614c40b087e110c9284607784e8941b0bf452e44c59166301c3b88823141a13148ba84e7180128361b28773179a0da45d644c59266237c495922510461dc45d988b3180e148c1cb8251141a2efc07f812700e2192c182936f098a078c4b987572d265a6c5f54a0d942228345d3c2fb174d2ece5088a0d05c20b8c5df8ba78c96208c4a5936f0a021d2c3ab974d1b3e4a4a459c16511a10c1e171830716290cdeafa837f0f864a2c3f78271066d1aa61318fb68b370424a92416b8a6e05aa2b6c2631f8905ae0b5856d0d522fa22b6c16b161205a408d82e90ada2f9c414944b17c61474b0685830ae2166c282972724ea056c5f58bb305f20d9439c96129067094c17c46a982d615b44198be68adb05ac2c1856d17c222cc35b82f88adb05ac3548bdf0ada1294a3f859d0b322024282815a916705ac0b4811b0d522f7c12c86d70b0611ec4598bc305f2098c1b496da916715b492287c30702142c089855b174e0572354c16b17e22fac33c86d7089e1aa40b4811b04b222ca5f8c44f2e4d05ae0b4816b17e24b6c5858533023615c49e39243162a2094589927516060b943b589092e7e2c325f8c16b0a6605a492186d725b61aa42998571278e046c12c8bf12c42468408d975724ea2efababc2590ae20b8c1cb88d92eae232c6065757a44a03fca60975581a60522b10d2db0ae2046c1b2962124ea05740ad8bbf0a1614441b38bcd0f864df49ae56218a664b6c2b893c717e2046c12c86d70d5246825f8c11b04b215c42c18bf3104a2fc493a8bb52c420dac17c56218ed603fc29482e923760e5c39c88d924d62fb28d0c679116517f68d08e8082d705a42fe9275162214cc0b5811b11a230243b582e3248630242b8811b18165cfc5fe888b0e724f04069897d2c4222acb0b8bc8a8771cec399943aa46b149c91a5753870655e2098d74926c604c2ba8c17b02f2076aba5c5672e955d3e9258be4aceb193c0f052b1806e59d2243c07707de02a405f92b1090d0e3e1c7924aae9b1d5c3a592011b3e2f6aba5c51909b5480e901815eae9301341f243b581fe492a097c163076904ae097812b0a255d1e25592d4ae8b034c9ec474d8aea1edc3a65743a44e4f62ba0c5e70dd21a92b9bc30b04f95c5e38788388d7b247435e56dbadb63ee2b7ac91f0c595b8606296e0a95f0314a574fff80923ffaa01c62f280601e2ab4c0f52ad15b5e2028082ac771354020884d818a213245dc76b1175586e03b82e90c4e0e5c46c88f5244a13c49255619881a0dc24c1c76b05ca260c9e056158a361ce493b91b92b85584e3b582532375561607f926a871f4a7c1c7538190364e02a0fd51707c94dee29c877505f64dea9a7c7f102914bce99f8512861314f418481388d2f15f434b52c584a60e52957c2e5255b584c1cb52a1867658541ca51a585ca49da662c1590042009c05847b98f724d323f9c57509924abc3a994790fe601342368ffe998715fc8d292c510f532f618092ac996f0ba49bf94c0995f4a7c0904c9b8ee2261a646c56d094a11c263ec771104a261a08ed2a101a60484091878302392eee2ba855a9673513c2c54a5d868a4d3a52dc3c72c752966979816a920b094c7ef97071f8905ae48285030cce3314b8b89050ee2330c0b58c8d197a2ce417485290eee1dec3338cc50f6e1d94281857d14b229741b09279196e45d449589210f121cbc3fd917b177524160b58c8d120a05ac6468c7d19864bcc59c82e914b632f42908667198a15f41b0941f124e24a4495893311fa465491288df10de0e5c1b29585196e) (ReplayFast.packedGroup 6 0xfbc7e448f1887a14941f78901082623c447e8fc989063eae0548a26920301c403b89cd02c22402524d4ef15cd23e629694ee8d2b1ce454e4481845e1a5455284810a6e26ec5248aad077e0f0455a87b10ae22fac54e88f90c3a189c5488533085e12bc54c867929ba0594baa48f9955a2ad45f58a9d0e72159c2b887b10a523f243eb8fab132a264429988f9124248ec5484fc9955a2ad454e87390ace1ec42db8339023606347e487d30cde19e4b548a989f931ce44ca899111c2248493d878701a60b84a794fab8a52281c3b2876b2a32045451f4beb8a5653ba503c7d711564b1a240c695154a08bc0b784810d6e2862240caa5155a2a840b783bf0782120454e9175124e24ac49688fd11ea258c5f58a91140e26ec040853b29ae10c430e84bb0dc23e2e2bd866f2d51281e0b78aad154a2a842408a9d22ea24ac49094cf140d12065568aa1077e517c4dd916f0902249c49588fd11ea2faca77852d15212fae292862707de2faa724c57b077e0f0cb5a4cc5877e0f0466246958d2a2b7c5504cc58a6612d4b364adf9052009c010971902ca141456f4a498786132c2b793688d2b08bc34a8a4922f22a4466294cf1569331655683bf0b6e1f243d8946f125222ac181945f01d22a7439c87d706724b94a794a498d2a05bc1178aad077e0f044dd916b1492249c495807100ee23f44908a910c9a10d421985030a5a12c454e8a99087a3314503cab52632281a662c7b7103a204450c86af0152121234ac5630ac22ad434a8a98949326ec1178aad22d624ac91284c7140f29ec51f422f861605bc00c85c5004e008411782ff0ee233145038e4f13762ad42b1916b126621bc50c8201016202a47c580bf04a2095c552882314924dec1c180831c91292650c89bb22d624cc4378f8b017e095c55285bf004228fc0d78a489f1701dc7c585391521292632589bb01fe45ac499886f003200842c280bf05c2094452496ac9f170efc1e0807100ee5adc5484e4f86f600840138ae0940f1dc4459822f1542209c50385392745281e459822f154205bc17f837b140e29544e68019004e00840418abf00ee02c451380a906da393a662c8b3045e33149d08aa0998b0bfc117816f198a4e849ab86af137645b449388fd27fe02a450c4cc58f6e4e8454c85792755303628b9196980f277403b8ac695cb3f647d58fc895c7139c5734ae182c602c40ae4adb815228ba461c109004e008460343238102193ca6b422f864608bc17f88b313990c8e117816f05fe0c8c2a5d4cf13b90c8e17f877106762b844d5811518020e0c56d8539138e26f48ba8927118623f417b82d904ca0c8c1b489a286471ec4191854b2d2a057a570c36706760bfc27389c722ea24cc46f92c513452a6e08a8cc494930c144b946c589ce2ba2117c22f0d8a533c53d8a6693870e0c94846c582de1b1411788b30616270c8ba89291156585c3978a9b1492278e53d89e295370cec0b786c522ea24cc46f839314f6538a524c2e114f60d745244a7b8706281a524c5c92b49281e0138021022a302a4e1c0270042303452a422f82de1b1417188b3045e5c5419d851d24ee235c46c88ab244a585c9ec84d501a6280c1df835d28d2443c568882327c22bc2117c36705c603fc459816f0d8a14742618581299e2bdc917855f22ea366c0388927125624cc19c88b7244a237c11793d9072e034c128946915ae10f499382bd03320c14a8d46c594925c6c52489c30d8a533c57646c595ce281c3b89715285e293449381150d8a0e0c47e85392af22aec0af86af266d29264e1881b104620945768ae915ce281c19d942f1266237c50fd7131445270e29794ee82df287c0b788b315c524d6397961682df287c49a89c302de2a6c1df82e91f1629eca67816515ca49d4524876b09ca2b827c5ca1f1b971f0c2b893aa95bf02c40ac4adb8a5e1dd4a8c4a1fa99e24d44e1816f1536372c57182e915be148c572942f1266237c56d8a1f14f52b6e49a89c30f864eac2bb8adb274e482c5244a1fae3a287a6e5cadf1b9629ec6e6c771130e47dc41194389b9724d44e1816f1536009c01094cf15ca5c545248c0d822a0e0c605c0b102bd2b8656d8ac9a7821ce44be8a0d9156585a49ac9350a6e2b7a49ac935299e2b9249ac2ff15c60efca2f8adb0e720584987816f15360e0493a8a7b14920cec3d8876b05ca24d217fc10929d505be17f816f249a2b920b7c2fd02c60bfca81816305fe0d249b382ff02de0c04571816306922834069814b0af62b2456d87390f9217242db87630b8a2b84351867909764552506c30115c62b6c0b7933315bd05be17f816f14190bfe9338ae506022b8c0738a490ed600ac2e4827d05fe270c17381631f162b6cb0f926706021724073802b04fa0d5c60542ff86ae0efc2e482ff28be03a41544c0b85fa0aa2508c5311421301e058952486030d5c18081630767209c1bd83b298031dd4362c1152a311b0e2ab85128b4f1b0c2d386c497f31a4ca034bf38cae52025f8c0b51ed52fae983929c97d302d471f4be780225b420a4d74902912f8607f82e72856489ca2340ef81de49fa5efc17902fe408c0bc902f062a51325e6c57925112efe17184f28adb0c1c40f83070ada2ece0b4811a8adb05942b693c92e4d213e07f884e8adb160c17c8253070a15b25d6c2e305ca2c4a58ad53f0dc5))) (q (ReplayFast.packedGroup 6 0x16dc3b187c327561574290858914f624ac49083810b0605bc1df83c1261e0c8c3eb85050a22261c8fb88390d5e1bdc378964b085e139455d8a4326322b1a191cad7148e27049d38acc81470c8c051802b15be2a0a570c9b3133a2742051c8b301452b7e6e680a294cb148c5df89f5288513be2b084ef09ee59242c44a0d8ee2208cb6040bb926621bc05d432381460c8c5064a49a99e2a22506c58300560efc1e08a0d097637345248a730a72193c2174a0d9c9e05bc015899d1419296e29c8434941b29e45378a0d125624cc47a922511be299453f851715be28dc600810d0a7226cc539807714b52b7e17f8a1713662b6e1298a9b86d6464a532c3bf0a5e517c2bb8c011366531c51b85232e89287e013802106ea2b82191c0a313c600ac50f8a4914e628344959225064626cc2918539077e0f046008a3701fe193c21a80710246049c06982e314de15ec1ab8ed8864700ac50f8a49064629ca524c583080a12f40158a8502de009c0108a17016250e49b84a1f805639244f54a0d877e55bc8ba8a8928f229fa4cec7711046261a051c0a30056372c54340a382de028c0138021016226744ec8af502de00ac54394d315fe158c8b5892711fa26ac35793ff15aa278e2bd89c78f864eaa4d5c7c307025c124cec02b150e04243ebc02700420e046054581804e0084058928a8a671ce457344e5877e27044de89dd138e1ce41e3914089031cbc1df87392cbe2b9a220c9c70e722772117cae90e722bea082c739158d00ae7278a7b08821604082802b090208bc52c8a5502ca230c96d89ab04b2291c174952f13c508be2208581020a00ac24083bf0ed60b942998af102ca4b6c569899d09ca15a41178ae88a67120401581050b0211041b382e50ed6282412c88d9124214cca678af70fae4f0428a8a488a670b9429981652e324b6c2b893ab02ca17142db94cf1002200c3518fcd1f723efc7f14a0984b20e5a220c581020a00ac240816f14f6230c2204a0784b2199e172839688831484137893311be101450382e90cce278c1b3839704b21102333c33b0ac65c549d48666940f26ac8d2854a93c7533c533499da99e2bea478c313062224423a8c3690ea1160653d8580908b0da49284581820a00ac240858122f2331452a89cd2ca22112117c22f2c5d211629487d7299e2bda3ebc76b077e469446c89212b864f04397884715cd1606082802b090205bc29088450b0209bc49488ab299e299c3d8833b0ac658bc3eb872f014d160636b840508830d9c172876b0a4216041db826f124e24ac49988b71242489446f95c30f1646941c985d50a9603fc26393d928660b1416080330c020c6418b884d2876130c2af84411221211e29692c0908b45e401547c791ba4754778446f8676159c28d87b10e72281a117c2d7278104161178481020a2bd4015846f13b2533c57f971514f62992237c8f915d614ec237917915f111be57a83c309960f048ba89291156533c084930f15fe240ca73857b15a9041611781050a6e2762082c105103e00ac2999718820b1204117802b15fe04144cb88df02ca2a6cb7b8a64820b2bfc19d816524b24b6c57c93e115a900aea678105045e00acada8481076e20e42378845108e2bd44ce8ac30f8e2bfc575946f0f620cec49488ab1d9a1f6439e87350ce2282447886210db216bc0c68887030a50e482148f186760d7488d48478b9216dc082822f090200ac41c846f0ec656d4423945515ee538457348478b9216dc082822f090200ac41c846f108a1d8cada83bf108e2b1c576862722ea45148b0892b09aa3e4c07489dd05d24f4a423c22f090200ac082883908de21148ce833b0ac6162449489331156237c7668739143d211657c8af115f62ba48ba8739141a24a2237c22f077e11bc5608af915e22bec2b1946f125224cc45588df1d9a1cbc50889d105d25c74514446f845e0efc1e1884515ea2b0c57f946f0f620cec2b189291156539c3ec8ad50cde15cc25e846e908b15dc422822f2b6a537ca6c84bd22a12116268822f2b6a0efc174857711e21ec419d80f509d61cbc422884721e92116422945491e30ba457b966b158d211e42383bf228a17242db9341050a0a6c7c990d5207e0104062942d22cd211e1df91450bc217948b0829b207d0f26171924a820b15c40138021275602c40b2815902ba1414401971880572b7c240802b157e08bc56194cf158e0cec3d883bf108a1cbc39c8901157500ae47889e302de113c240822f096e147ca21892711fa53b449988df125222ac2b0802b15b61ec419d87d701461cbc56d8739013e469498180a7877e2404526402b8a3e510c49388fd29da00ac051c0a9145500ae1df83b70b9200ac28f9443124e23f4a7680a701460fbc21e8bdd0d5e24cc46f892b0ac20c2c2c087b7103a38d48a188152b92330c1e4836504fa434c0bb9327018e0e4c42382e505d204124f1c8f1090208bc4f1946d125222ac72894cf15ad39463d8833b0ac639443eb49e391e21204724822f141227841b48253255e278a728c72f077e2b5439c8acd120303d4aa148f191e22b447248a0291e308bc57a816f089e12dc4788901081a3eac1df8027004202c47bb490182de08bc57a844f096e23c41df8019004e00844808083144e02c40548e5092030fbc4808525077e23fc47a8411078e517c5734901887a) (q (ReplayFast.packedGroup 6 0x533c51784a7143a13ac5158347144e14842b18589125246541848a2300e201dc4d181090b1913ae015810d1dbe04340158347144e28bc3678823141a16ac50b838306f60bfc5098a192e2a268a1d7cf3902190de6015835b895a15c49a943478056231c08643098e725812086c02b077e0f0c0868309191a2872184c10d02ca0434514802b077e006401083090bf215bc921881f24aa28aca80852b0d36268c50d8a230c4e0f1c04180771d850c260868a29005628bc1848a2b0ae22faca808a232c6a286a184c8d1021b28a401583c3078216dc086830906b6287425f834709310d6e1ad810c868f499c517947b0cf20d1a184c10d06f60c244f0825102c60d641d7435b86f22782184c10d061228ac29c8a27077e0f041bd816302ba4c3c04f89a322de24cc4378956861304345138ef1125624cc496892110de258c514802b078617142e483c10b7e16dc27584a106121abc51686e306b615f4337882089d70efc04f80bf06f6039c0b18071261e056c50994112bb6268a184c02b07860f0425091890d5e4cf450e410d944e28a450c8fbf021a285c1848a2b1de224cc496886f12c6534c51788390ac613b450d89870a0613aa276ca29144e0c245158ef1125a258c0868a171f7e00ac1e183c10c4e1b9435788ed09310c2651384ed143651b4499886f021a285c7df83090e9d28460b0928c8e9f00ac1e183c10936278c25f44ed821a285c5138a191f7e28a429c84e7144645d42af8933125a21bc4b184eb944e00aca698a2f09d628742bd84ec89d700ac1df83c3078219e499e92d90d5e187425085ad0869043651383bf09d628ac086874f22de45d44d1945f14451d3e29c8fbf14320efc1e0893310de1d3c04f8957ad7202fa3a7c92d12c624cc46f8929115614e4514802b078617142e483c10b7e16dc25091890d5e287437294e70c3a28b49c0929105c2582a086c4eb1456289c50c8fbf145216fc2db85c50b9200ac1e183c1143651b4499892d11be21bc4b1810d145a0c24250849b0d5e12fc3db929110361b8c2bc83650cde1d3c1ca4309813e02fcb2d8071134604240b08308821b286419d839506ca539408689a3022a46ca275ca271f7e28a401583bf07860f047788933125a21bc4b18957144613ac24d8499013e1abc05f86e500e2187431384331435255e2df85b70b8a17245138a191de224a4455855f2c5e533c51644eb8b9216dc2e285bf145228642758a2d13c229bc9b684be89d7289c778892b244a23d4490892911560efc2b1962f0f623b3419d8a230e5e1f6450884eb134523b65138a1914563bc4495892129a628bc3e195f714261dac17293c1275615dc51144eb8a5200ac33c8a1d094615cc4ab8a1a868f00ac3578a270ac63f24496896313c224a445587c90d9e13ac37182511f7e3f641a381631fe90d1e0158883068e0ddc24982fd11da0ec27ecca270ac6009c8bf8a170f621f644f083392ae93f262c58a2689d70efc01385530f56203440087b70f8644dc517917f142e158c845831f061e435c89087d9132a0a2c14491d509d645d45114fbf9f7e2a9412b8a189f7f09641298a28841b08348b349238ba617ec46289230c5925ae37d940089eb05844b5447d89ea11f2472c3812d9100e601c80da806f00dc4724fb98a4e4c5a5eec25717b92b7e2b38ade9187010c4614faf8a525c2a7d5c5e12c7504be1ba812e9f434db49c94c0d8ac230327cdc65d2e812f4e0b08bd29f270254af14f39a99a00aa76cd2c900553946129811a887f1594aa043bd877a10fa344c5790d11393e29391be835b5af40d64e498aea55126e6c6692b39331629193da998720749734c0b8a464e3a5eec0a92a6d2b7e28d921894f702a49d64a6f81ea59fa036c0f52a9101ae0d7806b00d929263e29300946f176401f9418943f047c03c49c78af615dc90948c38bca5cc2423cff508b23fb23ebc50b0ab51bde37b8fa1044e3e6a37bc22d04423eba2c0d2450a2247da299c369182d13a6943943089cb09c4a5f81fc864714cc57b416f831a4b4a051d15122ae1b648ad402b8146230c0158323136614a40b78a830ae205949d587ab1c9e29bc17487b724ea2a245f58a3714fe1dac9e585670e724f040698f3912f90c8e461816f0146372c4e694d315ee0c8c0b180e724622954282876b05ce53bc573961f0646058c1a481468647372c0b794d315ee028c46189cd15420ba42c08a550ed603fc1918ae7278225ec45b834f07024e1c13282c106d6289a191c577138d05be0b788c3014600ac1918a1f136629cc073943f146d0e7e3b580ff121d0c8e50f80a3005626cc191839f151223e453f80e7274e28da1cfc39f26da29fa1cfc5212e6a4cc2191c02b01460c8c53f873915125cd40158a7f22ea24ac91280a313661484b8580e7146d0c8e39783bf108d05be0518521005605bc1df83c1064629bc46189b305d213941cf80710dee162449587d70e5e292453f852d086a13a430e962a94930c8c0158a6f01461f5c39c8a488faf028c290802b0dee162449589212b8629ec51b439f873e1bde2b18a48873f0ba429083bf0b1248e449580d3124248941cf837114fe13ec9e08a4889cb29bc4d982e914e651b4495922511ea24841f7852100ee4c5c208812126fe135453f8577023904160828aba86471f0c9d5857713c6533c2e480a30f02) (ReplayFast.packedGroup 6 0x481c0d282b3051e37820d0c0550006373c1518dc5006613244b78405051e287c50d8de081b300fc0018dcf0aae1324283854f09fe37cc06c81b1038a07246ed8de31bda17543c181a1032225bc21b829f08d237941a88dee834337b43008d9300aa000c6e78de9081a18bc4a09207034a0acc1468de081b3000c6e780d9038a378a06cc03f1b26371401980031b9e132408f81b10392376c6f680550c0217543c196631bd225bc2029402807f000c0e38dce8007000c6f181a103a200fc6e280031bc60a5406c818104290bbe30089ec807f00fc6f980d90006378c0c082ef0006378c0e881a085df0a5c10a42198092595201fc1a10006378c01f8de903a2068402480d90302132410c826d07d108662f782188383176406dc6010c5900fe06c803f038237b42ec9167111a21dc0d080031bc6060426a81d101b603146f0827f042907060d0800303ae378a0d0c1a1074e377c00181d31bc506866c985570a1237ac0e08da9034220620e0cd93038236dc0598da883830e9c6ef86fb1bda364c01a8325110e481c17780d90006378c0c0850709fe124ca0084bd086a36a423481a1043a379c0dc8ddb00aa4c4415d8344818f182406340d99bd637dc0e0883501b10e963cd9636806f103401b41c181b2000c0e08de2874717f40ff41c18752371a09bc54f029d03660018de31bbe04dc06c82971be503666ef80d9026e0d8418340d9826e07042f180031bc60614443888d244621dc14a8dc5007e03641a2c27f1bc103666f182951b8a37dc1d1811b018a52bcb7d80d901b65c5439c8c0505df05946e341c180060c146f141379bca000c6f182fd02360e246f38df7074a04dc6f685d91bca000c6f182fd02360614448891f12aa223443b8887244637dc6c786dd0bf6505c31582f306060bbc397829d050a37146f0803f03820314183833b01b2036c2ed84090fc90bbe6fb8de5099237cc1a283070f9a1ce46f782ef17f90d162928df71b1e155c26084c90a9e1f243fd856d05de2c445fe8a59180603fc8ba922f124e102c1cf42ef8e0637aa0e0c7c90fce23146f741379bca37dc0018de3026e376c0eb82fd1b26046c01a83891bce20246f8822d294222544448324826f000c0e08de2818f133426585e72715000e6e380031bbe031c6f2838d030208549bb400385de04dc6f880c71bca000c1c38a228007000c6ed81371be206ec6c9861502f60b8426684cb0a0e142427f83450cba173c2f385ed0bde37b46f987a51bd210d43c1840d1a2d0d160638181043a046a178c6ef033f197436a41379bee1abc0018ddb0aaa141c0dd81bd1bda17ec09b86d70db237ac6f7819f09420bc20cfc5570a12067c40c42f19b8e141c27f8595097612f42348434826f364c01a81ff1122247c2ec80c705c20604264850b09fe18ac3168783080a10346f98deb1bd21c3c9b587db08d2371409b821d023e2c42177ca271b8d031e0018ddb05c2142428584ff1b5200ec4388d93018e37b40ff888d11820d146e28137023e02cc6db8dc702aa379c485828b1be61e943c182f105de0dac593490b85c2155c284850b05b251aa063c0c7000606f46ed4871818e000c0dd8dda818f031c6e346059bbe0e9e6d480b91b25031e0638dde84db108c6f540c79b5202d46db835d26ee0e2c0aa8de68007000c26480c70bca17646f48ded28e609b46d442eb8bd24d02063cdc70006031c1758de900860e9a2d0c54f0522053a1d3cdf702aa36dca5283a486a31fec3e6830685d736a41758891123e000c2648deb06a2364ca39842326c637b492784690c0237cc6f787830c5637dc36c83a5901237c21a8c1a100050d160a08dc685d7000c024826d9b2606860598db7033f05546e340038006225444480c7869636a2001cde7056e13240019223110e031c98881a51bda16848b38043006a37a4a398d92818f1324000805522ce07fc6c985e51bda51cc6f440039bce0adc00181a10452377c1d28dc6800728a46f28de7042637c415b850905c2142c0cc82dd1b1e155c26085a10b52180430386051bda0d146f0826d1276000c00380c7018a459c0cf888d04520da44608ddf05da0bac37a852910e246541a883a710250d462648c8924f65c1c64843458c0237b46f382131be20adc28482e10a16066416e84cd099e09f4144828b068a0d441a68dc51be63e6cb7c8def111e233c485819f0452377c37a82629217132402a8d9328e637a46d4845924510e965148de5074a379c1098df10a12155c40986f9121528a66f382b70a120b84285819905ba155c26684cf06720ccc13e8de1061a07b41358007225d289e1d68df69447379c4048df6943b13fc2ad4a1badc2215a50cc93d28da351250bc70f097d284e22c8e2c929313244a445198a3249ba4f0c57b17a9268e8a1915708b23cba4abc57b08e923b601a8325295601e2468c6032e5921d62d181ee9043222440fc03506491d3e32a94868d37116446145f9901a156a2b7c659047215ba2c6c6590472022c2b7d4a110ea05d2276c32b0ab513ae12995fc875f0c1449b43478ae24f1a086c10d00561b3c1a38a1906f620ac40b851124190d1e015810d075e12ac50d94cf145e129c50e84eb14560d1c51385210ac6162449491950612288c495922511ea24841df84ed28be15dc4d1811d05d24dfc1b844ed821a00ac1d784ab1436)))) (q (q (ReplayFast.packedGroup 6 0x46a28d9c36b1b3525fe1b592c490f7192429c897e87eb210c49c810307ea21ea1afc35f297946a60c694bf23434744152427384e61b9a8cbcb4b23272fb459251898356076a8c3c6cf230d45e6ae788daa2ab1a7ca4951418b621904abd4fc99f9231fc1b58c2ca25f44141c590e4a1ab0dac9b0508b84a62eaa82cc11507061df49bc828305bd3f8e4c38fe31de1367e12f8d9ea0931df43e1837f10e13f8e3bd91a69fb3074c0de93789f930da41b38c1c84ff09fc16f4fc78efa0e0c6b54fb5902a3ea63e096d49ad7205c6b588189f4f48cc34592689f370d34b124ef18702461241ed39b102d18f64c38381273518c617b88230f4218c431e883d24024d32456c8ad285d3b1e00f80170106463a2e1c5bd0b8539ce1b38e729d8702a412780bf0dca066403895cc9ce70dac6154e3381a65a8a36ac0a928f9170e2e186d49bef0dac6324df386d231926f7c2e3257a4f626cfc6930c821c6a6b7c18d2a5522d6129852905d20dac07f876b109e0e5c13591bb11aa236445b8921244a0b14a9193d9033a1754a5796f5116935b617284f29ad71edc41c4d698d6e02a437184850cde4b72489d6411fed214e48988dc8b230fbc42944afa4ea0e0c08a877d095e16542c882cf2ea6480c36141398ef20b62085c10b027134768ea893c99cf1b7c7f94ca38b82171c36a45a58ee251c497843ad8ab20cc21d0c5a529ed0e761d090a7073a44121d0c3a10759214e12b8852989f14846514bed86d24b125b8c49302bd286650c858a959b154c2ac8470959702e47da492f8706169416743ad875a427a441c6412a42367cb63447988f2570a3a8c4a100551d1e3b88818852701c4140c1e103ba0a4c140416997da34744418ce7125e05a47318b7082d32fb468e888319ce2b3456581691ad61d1c19d86851add05a64418ce71bde35b45f68d1d05d205a46b4852104de24cc46f8751189d328e13789f514112fb60b18ca32a3e2fb2651cacd1106339c0b480e719462b2cb92882b06f6058c0ae920d021e044c01680ad189e12ec1b68fe09bdf37bc1808d1c9bdf220c673874706720cec6b787b7103615f4763492f9be635ba441c38111064c3c5b8488387022b345658883241a058c1a4851102ba589447280912a3e4cfa441d63d1a3a220c6b682e90ed603fc1c0874706724e1c132826b189d220e0b48d690a460e049488883133a35bc68e8d6b285e1d1c499833911be4e1c138892f194505a60b4882d1a3a5c9c6b78def1bed05a60b281691a3a5c9c6b78df11bef339c6f9c33b0e8d37c69228511130d289e3e18a268b3b15c40b2859c944f0e044c38a272309286612c9628925f2efc627490584b24a6a3a3cc4f125e339c3a38d690a6e15c40b2972716e249d44658d6f194635b48d288d9244a5d547d74747989e24bc673836904a60e5446e91d5143255bc6b787471de235b23a3cc4f070a2b34565881b0e8e24148b7816116e124be6f7892f1ad137be1c087c30ae20594b61858102ba142c9be492f84a624bc6b78381261e2dc4291942f1266237c962836b2c7924be1c0930f16e24f34b938d6d1ad20ba449783989bdb0bdc4a54deba3aa5a826f4c0a90905379e3b592b69bcb1404281861a9bc75b7c84e4de19bc2416411190489bc30884114907c9bbf0f041e184990055376e13b83309b9f18d42e745198aca14625ddc4c91775371e3ba82dc9b8b506c7674dbf84a202dcb5341118b6204426dbd3a522dd36a6a27916e9b4702b48c84ae58af25a022d4cae51f5216a41878fa69b271daca914d8f8ab220342504d4584f21cb25d6c6a10af25a1a347c5630d1e539a517d4af1d020b0a516c7c329ed28ae9878b188e8f1d1c50d47f98f6e206c3fc4a298212058409940bb817645d2135c25306d654c20fec26b175a2ef20fdc1fb2aa607f2513c5092d95288e9be815e943f1d9427b933a943714e43b8882325f5284eaf587bb23b527b629388f5244a472c208494f87024e1a49dc05f09262302485c6d92951234e2ee803d07a5231636c894e9183024405848a19f76399c05c8eea90e3206437c881290af217c8eb81fe908f196411c81749083356c1e38d80906b1a8410c47d982fa59e4a5a467f8af64bf2302c573251117f64238eea8bb739cc9f685170a3a2e3a2d4cfa91f8d0c7e882831f219516963df87c11b3e508218fc31f20f5102636c87d8875306ac16e436f90821f4a035c36f00d50e9e5098e32871b177c8ec867e86a30c14a324345855a1f9cadf42db899a1324a5342b3861646f2150c5eb2e050a7e2ab95d884db36fc0598da284d70ba45d68b02844f05f426684cb0cc64aa20f6c01b22fd069e376947a834b178c8b3400783da09ac00385a9034d068626684cb271903661138659007e1b742fd88a111a61afa02dc05b0b4a07ba01fc2272939000e0018dcf007e073c06c8dc7028237140d08de91bda000c6e784c90a1213fc15082931be6378c3d284d50f0606345ff41a18006373c01f84c904da25ba06cc03f01b2000c6e7854f031a0bf40da81cf029e37b46ed8de30006373c284850b09fe0a8c1468df30f4a378416d878305662ef201fc03f0c09036601f8ddf1bca000c6e781370532378c1c692e4807f000c6e7818d007e364c0018dcf01b20a8c6e28033036207140e48ddb1bc637b402a8601034237a42068a1f10ae) (q (ReplayFast.packedGroup 6 0x3c5c36383910dae04bc2c191150e1a1bec89186bd08f612da35ec655223617ec75a877f221e47e481796530d7a221a3bfc6550bf65afc35e88e28c53022c043862920f51b1e0978583258d1afe22c91150846443a303d1230b1a415a27ad12312763daa06ec11f01b9102e15b931087234484111c707222906a62448512822f0abc02981170352100482b806f03aa071c88d92b3205d04be40a8223064e04ba098c405096d04be30382230262098409741318c0e088c098899d18725c8469d8c8b15422a7c36b8b5905ce43941c890a7145a39421c8c1d3037207440e2911b20ae3ad481785d9033a00d403b94188263181c111899d0c0e088c1c890e50d7e04240b088f3233204c488784f505ca360a1c8c3030dae1b1c1c88833214d0e461708e211c4a09440e881c503a606e475a902f2236415c02a80350bb218040ff88871122481c48f93111d0218ac316836b08160e4446a839f161d1b1e12f83811de258fc367802b1459181e11191151de2500431e405d8c0e01740d146bfaca22e3c1718cbe869b283436586c70f8639ec8fe8bf9069918a61eb8f6a89eb3294b008c9888ff124c8d3423382aa3f7a111c81509ea08cc08a80e707064c0cba982cf0efa4414a4787bf2c8e41ec30b8223222a25ac37690a704a654a417c42239872088c91390a6846713d47ef816102c608cc23f8155220a49fc3bf8c1888ff05840b1847f0a7b14f47b541ed83da4cb229ed0a7016a3c5a23fc23304a211fc7b5853d0efe02a43148b7d195a213c6a546299ed61b3c891823f048a41ec82b866d09421004adb453d9852311c60c8909164511fe7b58233230e101436b847f01522df465682e30a7a439223fc2510dae38847128c29183231645918367072a445446a87070df61c348909123223619542e9847f0bf60e7c35f94ad0c5108ce5ac8c3919a2322c1b6910502aa3dac0548d290d9e461c8918d130466091403b90a720ae06ec75a490986ce213a41ed10f24b63c5a27ac4f5102b05947ef44f5a5b24b4c27a8d391a0231942758369214e44141c18a59102a439429e8405258d205617282e31b12329c5c6453d83a607440e281b922363ad481790570bb25224a0a81c089eb445427a87711c4612fcb7792e3022a3f7c0a98151107913d688a84f525a6205429e8d1f1ae64a6c6528c5116e6429c3b58d6f04c5205608a8fc707062dc229ecfdf097e13d4969853d220a20f405794011ad620543bd87c1035e5b5495f8c3924fe306241ed10502be20f47b5917d0a22044c3698813035e1efc82b827d04824a94865453d87f20d940aa81531ed6363c29e890909d627c48918da32dda08fc100907a93e30d941ca88db12c60fe471186af101e122c37192e30e8a156c33c8515083e15f46c68cc1172236146f791bb09aa443a484c3650a7a322c69d8b5905ce095c87290a703a21e2675a80b31e2d14f661c8c671646306427596510a521e24b13876b01fe429c8728def0e5e23540e280d3242e0aaa27ace23021213d429e877125c64b1a27ad11502c204244f8930f07062f4c479859b25a6388c25f94010922123429d92e312061d943bd857d035e13d44848c5089eb415c891859b257e08b40be96d5214e171406f84f4921330e46338c1918d231741728908a5b312ec88a52d382c63f7a42ac0ff05c621541c94d839ae6360c1e38d5ca59319b42ad4b158d5e2c52963c4bf22294b0e2ec972aa57b075475a52b781723ad2915c66d24554aa69548306807f21e401f52a9980619e45f7497980ee149c47a922512f14a9615d8c18a4ab467c92a497992f248d294ec0a929d91dfe93f836918f50ea63bf83a8a5331dac07f9298a53735c412a8c5084ff04541c1877d04fd45060c6825f03b935be29482e901fe5c7c1b588d5237237bc45b872f01a635bc160418f831e450294cc36b05814a363b582e50f1546a613891a88c835484320861710314a1e0af809f266949fe1b3836b18513e6e39c8f9a833709641298ba88207066c081526f9ada2c02935cbed160149761728c4ea4b71164890410382060b128ddc76b05ca46ea92cc36b16313e6e17292c32b853b0e35b8ec2945b1f0c4c38ef10c7a0c9c1c08a2d1f361ddc3638bd11b3e24ec5d1427f84fe4de22c8c6270b211e263b582e525321e2292ad3cf066546e61c991b91dc1248e36c89228d83180c3605251a9a61a12927cddf28490d463ab835092170d74b4e43ab8ba6242a1d2c3ab0749391e01a81fe91a711644694d458f8a351216dc5e905b5185e36586c70d9e00ac2e74525a6ae1b1c3658edf0056185a08ec52502392fa6b1f93fc873f14a41cf48f784b2586a462c5fb11890a5e72388f7016e2fa2077d25d052e03ba3bcc77f0a1a1de498d4e53816a394a926c7c325164df4afa524584ee4cba921d0af016a3dd291dc27125bd477e248851291071df408a83832c8e220a6e7cb9705c6331a5d1cba3050219046e7474d903a1d323a8c3c107861d423ecd28926550d361a6821f0436065c0f881f30fb1463e3c9918e905f20bc8ef52398e5e094c914c3692a65489e37d9114a4331b3ca5d4a05940a24f224bc069092e2302901d19f26a947668ec93fe8c27184c28951db8eea5aba8ecd2a50b15474624d802aa3970d9c6f744e585e613928dfc2f32bb946868d082a6a37b094c63351a9869a) (ReplayFast.packedGroup 6 0x1b4119911b1e2e00c427a844f1c461b1c83d91cd10be225c4738e81256208d4887910508c2119c2fc45a7825e06c427ad02f00da04bc09491211e2e00ec2279729111e2184110809d20f60214043917f1ed644541d8c6fb08fe18444c34233825e08cc0e4902e846701b409781291e2e182437a9121089e00ecb94888f10c2088404e907b010e469c7b584932229059e02183b0825304bc036844f02ce04a40e38eb50466446c2d390571e2e02cc7b583d7257e00dc27a45a7825e06c4094d02f00da113c119911b0bb204a483d8f17038708849fa9482825340bc11981c302ce40bc88d806d089e04a478b80850076215c04e4233825e08cc83d912303aa06f475a90570b1a3c5a119c12f03aa08ca27ad10f08f711a488a43b1a3ae588a119c167025e0f5c3c48f6a8387059c891812f00da113c1038f1720f618a432c822110be21748eb91ed02ea4afc0de8209223507062bd928882cf448409781672236070c0e08223838e3ad20e0c1c3224601b422783ab12a2239c4a69207025e388c958910f0446415c7409499222a4afc1218f6b08c2119c10181c12209088e0d8812e8387070c8914221807647320e1c06d089e0eac4a891d7205e5ca478b4167825e07240979121257a40bc2ef91230386059c82b41c3a912221c90394a12932090c7b582332209059e0de812fa22a08840e18223008e01b478b8469221e00f423590a7089e04bc89186ed039e446c2eb83b120f6022c04e826110be101444b81b520ae0bbc7b58493235a059c25e43b1844604bc8918f170b4e429a097c2210386088c0368f1708d2443c01e846b08c6429c2278e23007e41ec10581cb025e13b40fc8bf0807f022c01f809c838708840368f1708d2443c0e1885f23ae1d3a0e1c1c3224608840368f1708d2443c01e8223214e113c05a809d1ed6022c49d907a83870884036902f1e2e11a4887803d0446429c22781c322361b7410485fb110e223c444920710c222a405a809d1ed600147ef8155220a08c40d1825b20ae06fc89741c3844201b478b8469221e00f411190a7089e1d3c443888f240e218405a809d1ed600147ef8155220a08c40e1949720ad088688a912109ea446c2e990a70dbe0ec4111806d089e3c5c23d9123036a415c300822120f6169e49d8bf088f744840368223076213d4853911b0dbe113c32a85fb0756253490391ed123a06d482b822d05de3a3c36081a31ed641ec23d8053118113d61d881cf04450ec61d891148443195c11093c511310ec689090a7205e01b42278f17043e00ec1d8905709ea446c36f8209290e223c32a865710c2448c83d809d010a471a1d8c03b214e177c111806d089e47a4443889123da25545f983b089eb070c11143b1816a5bf427a907a838313b40fc412fa14e44bc1d8811a822f019c46040018bb218040e089411286481c44481a30002459a06cd45d288501b608b80d9221e1a0c75a8f170d4e0364887812f03223c5c75a80312ad206c40e2806c825f3c5c75a812f0d4e40bc78b85a71d691aae0598f6a825f03648878117025e1a0e21191148c0f0704a0a9728825f04bc890406d81ea01b482b90e5051e3e4443996e1219504be06c910f1e2e045c09783918bee013c4e3819101bb03d40a7406d89a201b407a90e501ba3e42097ceb50d4e40bc75a8405025e160c88a8421223602cc7b5896b22461b64a4240d9822e0e44303877f1e2e429c35e9121222a10b488d812f0b061aac83d808b016a3dac34180d922451aae216841d0be205e4331946104161aac25586ed0afa20bc01580810396284c8729293029a07f49bb46bd880a1afc2ee88d3119e098405a8953222a022c7b586bd20f51dfe30381c707211b1e10187ee8c0f0e4478b8117080a04bc2c1902f0bca1b1c8908607214e4454216911b0412224448f80b529363dac89186838dda5002303cf17022e0e443639121205e04bc2c18e23222a1c1c303907b0d06448c0c38887240e47b474781bb20ad1a0e4b581bb1ed6415c3418887030d181e10386072b59098601e82608d8f40bc2f2803d080a4dcc46946bd885a24ec88d83ab22450e4678b8eb507221a9e05c90a68723388c1c886bd041e17c488a87072afe1a9c2be91fa8d7b0e4475a8f17007a045c202912108b2234c4758863025e160c059809d1ed6022c88a8fdf20f625ac0aa81b10406448c882905704862e821c8ceb51e2e045c202902f072244842d3c5a72229181e953883a8b4f18a409785830b4e446c723888723da02cc7b5896b07ae3f7c891907b02aa1964882823d02e9169e383812f0b06179c9a4907b016612ec7b58493037a181a1c8c69b205d045e78b8117214e0e442d3910f26c60124a8b80b5235a3daa2d3c391022e429c78b85a7008e02d47b591ad02c23f7a2d3c6c70dae1af478b8117214e04bc2c1874f110e247488a86ed096e448c23d80b51ed63f7c0aa91050462169a3a7d02f0bca00f48b346bd9e2e0e4408b91150d8e1af4853812f0b0612dc5f881cf28791af63638f17022e04bc817912108b2429c36b91150b0612dc05a8f6b09261d3c8914391822e088e85392b71e2d045e3638223022d098645383d2822f1b1c36b8391025e160c89091150df612dc8918655038e40bc35e910f0092507c99c91ad263a097c13081d1022e046c872936f03f91af6b748f168723))) (q (ReplayFast.packedGroup 6 0xebc183463186ce0da458b43af959603bc653834f06ba0ce41d78563070a2c445e48ba90a460da47289360875f2b2c077835d069e139c6538631070604540af809f05ee4b8414583390eda1f648ba893310de2e6c58294f1075e2f0a3ecc0ef09ce0d3c1ae8bc48edb09642b1876d0a2e45d49b0893306d221bc580965b075e2e7a3b6c56314321a9e1b48ba48c630ce43188a590d4e39ccb26971505c6366c67d46a78d4e2d2c67d82e329611a9e2b183672e2a4d8428b8b868c630ce431886a7175e158c5db851726c20da45cc46a78ac61a9c3b6851722ea4d84499836b11be2c6417183988edb158c5a38c270a464352398cb0517362f1417191b28d4f158c1b3971526c2145c5864631aa7a09545cc9715173511be41183052356252c397846e81df2b2c0a2863106ba0c1c2b1835d06720424987816106ca03bc5ff851721164d82318cacb028a0ce41ae834f16260c1c5e58523285e24cc46f8bed175511be28a81e687eb24e43b683f486af145ca5142d382fa4eec0af42898ac622b20f3c56303cd0a1e41182f70efa18c494b951084ff15ec3ec41e7aac650720a2c1e71596051452e830302920d741838bb9069e03a43b582e5178e2b245fd853110c9079e3c08357159605140a482d30efa0bcc1ae82f913fa2804587830714060d3c1748bc706d20e0c08a827f25c2057c14490eb1f1e0664145828704ea027c0fc883921d24094441971d1ca241c439887372df2439c46a81e71122228c49f85fb049d0b4e5658149028a0d74587830717720d3c2378bc6828b0d5c1ae83072c3a24cc46f892911560d7408d834f06720514987816102120d941c180ef07260b945d79631176d0516b0e893311be24ac91288f5125222ac2b1835d02360d3c19c82d30706045493a877d0512051435396311d9a1cbc47791e712a62c04aa78b9e92a7587449988df17d923be5f68ba48d4f046c5cd8b0505d239441cc42d38f0207f41c982d317325c745d742d3ae3e0b4a2cec35d069e2f1a237c52905d2052419c876b06ce03fc93b8ac91bde46e446c8bfb01a61cbc91291e72e9d0ed6261856711dd03be2bb80ee868f0e0cb23892e823b01dc49088f5244a0474ac8414992a60d5c1ae811b069e15c41da816d08de0ce42ce816528960d1c465814902d512be78284af218916762b6857102da1e040b2944b068e16740b5414996262ffc03b83c70291167693a86a703fa569c5868b050b3a2c0a5bdc077172d27c694f91a492a705941da835d08de15c41a3816d02d61a9c7368077161516763b582d68b2338c471d84591b6914ae7298e4489673b1472284591da512be22c90b4829315c40b286a702923992237c3b502da0d5c1da971b076a460c4f8846f16a22d74257859d094a254a257c46f13e20ed45ad84b30b3911be1b0846f076a5c6a237cc0913e20ed48c1859d2e3205942578df1094a141428a852b02b631641b28259067211bc5998b8117063e6c5bd446f88de0d74589446f8c4e164458c8b2916422c5c3b5846e98b32db45b58b2f168258cc5b24c0986c20ed4b8d89f106720ed42ce971902ca12bc6f884b30a5629645ca8b9316962e1c3b582e505af1ce42b393c105ae50725f8c0b51f0127c60b28bf1076a0d744f88e6c890f095c35b8486871f0b8c07f8367071d2fce179923a92a3159c4a84bf18ae2059496d86a6876b05942b883b50a6e1a9c202835d02d521ce12c917907291a9e3538021269d1a9e9a788730022007c02f86a697b714a417496311592265427d93849743035c9914acb86ae57ea1dac357076a57ea506ce5f15963ba23f7c7ef02b9254e5aa859116350b66afa928b0d5e4d1214ac76b25d50a2614a828905b1209639c8168876b05944a98825069e0d7419c83b50a6e096493a816b16262c1458181fd17410ed6412927512a614dc1ae833902d607f4af08a0d11b2189c91283b5177927c603b816a92a720a429b835d162205944f88829104a49d452c82e3069e0d744a98c09179258545fe4ba186ce1dacb274b71916a30aa506c25900ee397c73481d31cb927c61ae856c93c31bac6ef497586ba0c1a4a9c5712e7925462b481688b3315c40b296c30a0a16624a6c5672b79250e7be80b31e59247677c80b31e9d242632e84931cad23aeb4e89e091cf40b47a2823f201d238e5ac82e719151aae40686aa914f4444757840d220d20ee789883b214522661e083c323a121ce00d93be90c712347c948578afa534241dc0b51ecd20ce2be814e902b1a747d340658de601923f5c0771cc11e26a45931087630ec4a47477f880a12fa032c60908fd018603080648e9f154c4ba46ef8aa61faa315c6010bb218aca0a94828d8346147da46bf941a3ea45ed46bd8cd2395a355c4ed1b991a9e99f81588d074cfc0af462983b61854abd432d865a1cac13e45f980ee356a2d3c2fb256912e6a458e8088f7123427696d4873b02e478a4233a3da3a3a111c405097104be88081551fb904a620283e680db5054a4d4037844601b423d806d089e04bc09482230b4e083c0e38eb50dde17c432e86a50392446c0d890571c4615e4119907b04a2443c01b823504c60e747ef45a7a05e4454111812f00da113c711846908d6443c78b823320f613d611093f5030d08ce103883b0f8604ea111c4f5025e088c88a85a720ae3c5c355812f0252) (q (ReplayFast.packedGroup 6 0xcec18392f91cc6301458782e9072e1a9c46c8bb9244a15b67d784b981a620ca1bbc4b90c590c061b0814685fb058c5838b0f06020bf460242f985f25c84587437586ee058c2c042fd86c20be407395652e4a499c5e38bb9026620ac18382e70ed61ce42b387b127f24f04069897d26b622ac95487d285f315b417e8c0506c2280c17c811b26ee0dd41a78fce85f30be44ce8c0285f30b8c36b83850702096417c826306d60c1484b42fda4162ee43b6830705fa5964099476d8702280c3fe811b0f7a0d549058bb90ed60b9c07f876d06611ff61ba8163069e503217ec0ff0ed60d84173878109a21f2439c888b273e2b7c069807100ee0f145f287fd02364ddc1ba82fd24624fec7ea94111c9649f23fec361129e1db6132826b05f11d16602874513860c1a3a2cc05081e039c60282f91ca2046c5e3836106760da41c183df213d0cde3538745060e30143d8833b01ba04cc4a68337132d1d16353830706760e141b082f721ca208c13187fd21291a9e4e196d91fce300c2be8115070a0e0c3db8fc702be1abc04f826304b22824b8488d50ab6288c47e843b088612145fb456da4162ee21efc4e70266159c182825113fe280c8f89309124a26741b2872f2a662f1a006c3610eaa00321c7c3050ed909ce39787cd04e503762bb836101b90d2603b838f28d90cde46f971d05f105ae1ef88b90e8904ce0998bfb176604cc5fd856d029215c429b8b0d066e2f1419d816502d6052c93a852701a6472c5db433782662fec0a4816507021602099c13306920cdc5db43498692046c3538161161a0b8c07f852302660c2c4fc8827060e0d549e69251129e2ffc5fe82650ed609bc1358927125624cc45b8921244a237cae18d9327b2049caf0889712ed209e099834902361a9c0b08b0d0616209c36b899d17fe22d45d248278d4e05845868523285e24cc46f834902362ff45df8ba48d4f04cc1c083610b0204ca1a4c13302c60dd41a4858082672f14353811b01ce2edc0999377161a0dec17e8ba506da3fac7e6882705ce2ffa353c6a702662c34291969f174a04cc58689fb06760c1c1c28e51072e0ba497c8bfe93f74b145d241338b364c3c0848161013e0d94583811b1e822f8c0998bf513f6401c1c982e12331401e583811b02c20cec929830693f7235446e88fd23aa5232099c53b02c204242cd89fb13f22f4c05680df010204ca7a0cb0702364c3c1b2816124ea2e945db8e51255e329c5ff475b84a2454c8a645758aea1d6a79fc17d279d08e611c9007047e3cfa11cc24504723d0285cd6dd22b5395e85b8e572171454e36e9152a2f3111423a51718aa205327c8c48b10ad1fc60c68ddb0fe23e4403e900e9087035c06a88428a3314643f78bd69dbb57fc295c52b016e02e476e4359ab0a4b5a12ec2fd06b2058c1bd825c86df19e41b79442a25f48ac100410b875a11c203dc07b02151fc61568f910fe246b4aae512387fe4642874c2ad019a0a9a86ad0d50a1e057a86ad1910d05432e9d78294a18b15842af8168a177209c9325071925645ba82bd45121993afe8578ebf01723c8a816c469043d1dce9348772a01f58fcb974fb5aae630227d3d6450b113e6e361881892cb0d841568965042d376e1b08dda9f23011c7c7c04505593e361e7873b27ad0ae639e82b89ed70adc9ea4f458eae0ab2774c37d2c7d3b1e08193229ce7095c05480be9ccb44cc18790869cc305fc0bc82a69caf1b6485d4e5382fe16e40bc85cb0ec60a9a71dce6d1f8a02e47774e2580e236da302c4c90c090d1e08a83270efa35a41a34e21831a0aaa6c1c305055935be18295ca801b1edc40d93570fee00343d0413984ea04e26b4c361145f16cc0cb869329a922c6069954c912f22c444b8a2e98b343cc15b91328fdf1cbc06982ac8b0316043f7962486bb095c1ae48e3aca2238a604c36128b12fa61b09508922b0d8448a4bd986c24ca25d3c1492a4d2b2e44c942694030d8499040c9827a032214ac2e7052927f626791a28d7f208c35f49a186c255f24bac36122e10aae1b082aa855b0d8415642a786c20a9a152c361054925ce1b0954692a7095c6b448bb81fe22ea0b7c36102dd1a261b08688868b0d848d042a986c20d12077c0ef05510d3e1a78be891df15f498a48ad86c256fa439c0ef29e51f662b091d88edb35143ea87a48e63095c373459d8a5a56121b0c36101dd0e3e4f6892a86bb02a4b1c428b877a1172133d42b2966131a0a2c73903cd032613380c881df25d40778145029216720a2c149159603bc0a2838f05160d745ec84e710461dc418289250c9611bc4b9872f0e963b1c30b8b0f1046192c0a483af0eda1cc4a99476d82920ce412887130cde150c4cb88df07260b8c5dc47318ace2fea1c7c14501de05241c7835d194e2c3a1c7c145060a0d740778acb070a05241c7838324ea045413184eb0282057c04f8c0306720be41b48f8d212e047c439446f860a4e721c7c35d01de2b2c0a483af17722b2c19c82e30726235c455835d01de05243fe8145060a139c1ae80ef1596052419c8bfb071e585c5f2872f126d0ebe1b3836918310516077814502920d7460240ef81de0d7456583af060e329c273834f06ba0ce4237873085170bdc970828b12491cc639889eb13ce2e9c5d7446f86721db44cf89a108dd1db619c852303ce1cbc49243af86ba) (ReplayFast.packedGroup 6 0x4eac337830715ee0d840a780d306f6027c05f810d10d221ac91288db0b3e4a5452a920b15050dee015832187860f04834430780ee096401583c3078245d46db892d013e258cb3384a085f300ac1e183c115762b9c03b916f1b6e24b404f89630942226435784bf1f161b8a149c57b2d5108761b0817684370d8c0064177843600320b1c02b077e0f0c64641339f7e046e12e800c81cf0874006c36105f2058c183856301ce046c0068161261a23cc96683650266145c0bb8739194e422c7f2936082ef0be4006816111e604cc2a4889a801b00340bb41fb8a4211e4b0e400d801a039c7288b0082ef00344cf8163060e039c08d82f901ba04cc28b9175125224ac455892102ee2c4c39c96312b862c148e48b0282ef0be406e813322ea24b44b1893311be00340b1830701ce046c3b8817716060a4c19d8b05070258944ce88e526ba2c440af86af0cd2142c99e8b0b0af607ea149c0e7023600344bf8b0082ef0be406e813322ea24cc46f800d133e058c18380e7023647240bb8b0482c7039c08d800d05f215f43db94cf1cc6267c0b181330992066c3a68b131622148412c826f125a258c14987fb0cde47ec3738e490c4e2c22149c1630ebe04ca0fcd4cf0d09058e2be814f05f245d449988df001a398c3db857d01ce046c2c180d311361cbc3fb87fb103620743378b1316220964a1886af1f8e49bc58140e781ce499c18340e785f2158c0b180e7001a2c1c906837b16061414288810f02ba16040fc8b050b5209f43df87272aca206465e813317a22c4c39c8fa30ed63dac7f4426386ce281a0bbc33b24d500360bb920b001905de006817701ce046a0cdc7b71036283a0bbc17705260be42918399001a1df40bb8293070a04541c1815f2c8e0c84183857d0f6e5b649768263033637fc332937d0d1218541cdc2f326f10c861c282f90a46158c19d9361143239441908ba887330e1417c94cf021a0c1c72892a0871727cca174177801a0e0c0bb429386ca0a4c0bb437581a62202149c00d06d20a4c190c2f90a465b64183942f125222ac19d81e70e5e04341438bab2c620374099429386ca003408a815f03f20da41499397070a0be4291826f1266237c1cc830f04c60bcc832429386ca0e1417c800d022a057c04f83690a460ba41c5838704c62ea45d590671b5236dc94884e70642022c08f8077060e04cc14482bf0d1e1cf41304177870a00344f389eb022a057c04f8177126621bcb45965b05262f0c17082e925c22f2c29c894b040a193c5cd826317920a3c9db80712d2d0a4e0068177126621bc4959225124224a48ca838505f2160c08a815f013e1df4b2d8bc305262f246db807106ea15f44e187b710662f2c6b580d3196e1abc39784e886eb04543be838505f2160c179826325c242646fd909d27d220e4b4b828f04090a4e5e1811502be1df44f589e913ca279cb6c830701ba04cc1498bcb0a7237b2149c6d705f2148c93d93c10e721e8c06b80d509f61da43c383c5024e18742eb807100e60bcc316843323c225042558373010a02c20bbd16f05f104eeba19174801b0dd408d800d05c605dc1498307299e0e6c09d8b9b13be0d9c1cb82590d0a2ea21cdc3750236003417c852311b2489425c93d88527046c17c8523285e5c54499839b173607f646f8a9a82ef0dd408d800d05c603fc17c85230f860e04b129435272a25240999175245e24ac4998071244a237c9ec80d32be20c1c9d3813b17563ee44ce8305173e098cb3a413b8236394454d400d801a2ebc09d8307070223bc28585090fc104ee17c8523285e24b44b1800d175e1f0c1ba811b070258940bb8771133a23948fb8a592ce2057c357850b267a2ed42bd813a82ef0dd40068baf2c4a5b8c17c85830f9220e408d811903fa2ef41c08523285e24ac91289210f8650d49ca894902661ce49e0878726fe1d9430e837110e20a4a006c37502360be4291800d060e50bc19d893311be2fb45cc400d86ea046c08c82f902ee2ed48b6893311be2e64728800c82ef0dd408d811905f225c4b38916f1266237c5cc800d86d20e5c170800d03f905ce0b9817705790dd61d982f90a460dd40b1856d05f2148c90692670a0a0c1ca1793a7125604cc2bb95848adb0be45d7920d06f6499c087815d060e07e4a1787b10b5224a413e956511561c9c0998739129a3ec41878fe88767058c1d98bbd217651221d9d73b0266058c2a482f922ea24ac91280ff02c60dd4291812505c20ecc5e5920d06f61444087815d29f207e45d585a906da09f47f087bf17821ca21cdce5117350dbe1b08fde8327064c7a243378a2e157c1b742f985f20bf62b8814902ca053217cc39b05fa046c17c8bc706ca0d9c987833717710e6e1cd83df82c203a4180439b85f22f1c17e811b13fe280c1cd8685060e0cec587833717720b8c07f839311ae2364455922524962f941ef8c0509ce286c49a813287bf58c409985770b390cde58782fd02360be419b8bc687370d8417e811b05f22f1c60182590d4e0f7c587839b17720cde19b82e90e890f7e0b086a887370bf408d8259161e213c5f286a7072a235c455839b0ada0c1a1cdc2fd02360b8c12c836105f22f1ca738bef0736301418283df21290e6eb18839b026515b617e811b04b22c3c353839511b248941b092f90ada3012353c2fd023609641b082f9178e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57d4526432394e657d452142938526029e19180a70d5e03f408d94cf107216dc01f821105fe148418385c90ec600ac1bd8ae9045e16248ae8929092622ac31e96311509036606c933c86f70954290942f126624b446f8963252a35b499e8a79064e291a191c0a70d5e084417f8521007e533c57d8ad728860954499892d11be258c37295bb0c3a2b1ca6d89dd14ca0ba4533839724160da454440a784220bfc290830701fa533c08d85891266237c0538afb1f8e35b453340a781fa533c08d8211060e0bfc29085891266237c49488ab107216dc01f85c50d4617243b18fbf06462ba40b494e71ada29fc19380a6864714842c4892911560efc39c9631229645941918ef114f10c8e3a8809f08b22ce217fc03f042203f4a67811b15d62bfc56a851705fe20e457c944304aa24a449688ab12c6539c99e8a870d5e3bc217fc21101fa2bac28b803f15aa533c57f85c90b6e1d8c01583c3001a094ca17893310de0a4c3a89747013e2b0c5eb965b01a626844ec42938d9e00aa01fc02b078248542e285b7299e0a4c352866f089e03f400c83c30af60e645ea803f06460bfc57c43238b9203f42db94cf0ec616fc328811b1072458479b8211060e14842c48929232a22ac1918aa515f62ba456096312e9657e45424323877e452c2eb8627152209844618259011641148648203211900fe2db85bf01fa194408d94cf10720844183802b077e1714265822f06c20bfc29082f9020a446c8a28f31007a1624a7e892d12c65a24357803f0ea2422423d913507121a5455a4307a99e157c2b18aec85ff084407e94cf023617242db876315d62ab4561830713b203a44d0421185fe0a4c07e94cf02362a841bd8af104b22bd419185c90b6e1d8c41c90c905fe17142df86a5040e08441cc91c528aa45821bdc35b05fd0de6b07800c85ff03f4a67811b15ce2bd41918aa10b9216dc3b1802b077e0f0c56882ff021a094c1bc890d1e722afc50b83c721650de601583bf22960f1c8ae84ab157d0bfe56880fd15ea533c1918af7023617242db87630b8a2bc43518839243d0be6a678627020908bea6780fd045e2be211ecfef0b2a4512099d06b218e08f485740fd82660edc08d8379154203f417c8abf05fe00640108083005617242e685b706f6208c90c86170f861d442d58a8302aa0cec1b087ea88f3377c76786f9021a094c746437986f203f21dbc37b0ac60bfc00c802101fa0be40418133023600ac2e485cd0b7e16dc41192190c2e1f0c3a885ab013e1afc0aa916b126621bc1db8a9124ea596c08681af0ded0edead38a7324ea5c54521437b81fa00ac76f82ff0032008407e82f9010604cc2e485cd0b6e2b1c41186172b4e1d440aa85aa86b700ac1e0921485f300ac1df887a82670bfc08d89bb005603f41ad89cd0dae0f0c0868253026627742b18ae1121a0da419d9723137904ce17f82f881fb0bfc07e813305f31f242a5413381fa0bfc08d89bb13a209644ee88b3139a55bc499892d11be258c3b8813306f626ca099c9e323ee55c44e040fd9166046c7df81330d8a04cc57891751266237c099811b154a03f40868a9b18022962099c0fd001a0bfc00c85bf00420be428e83b704de157c494892d232a258c274866f026611e4373857b073218740418361060a06340a781df068a0a448ed81ae89d3046c1498fbf08f30edc17c851d04de24cc4378929232a157c006847909d21abc7d385d30a92030405f809f010e226425f84050b0209842b6458188b215b69eb82bf0e5e034c6b74549876e0be428e855f09d21abc7d3861d08f209bc499886f01fa00341df807100ee48dcb788ab7113219e404f8ac7017a15f41b184592cca053a274c3b701fa0efc6ef8751097e027c6db80710c9e48da23cc3b705f21474137892d12c60efc37386e30c3a1abc6ef87512de2027c71243b782360efc5508259076e13a41498479132a264c43689630dce1b8c30e86af1bbe1d442d696f089d3046c55082590b6e17141e184cb09d229542a48a8310ae278c35145498b8a16dc1b3884f157e0e64a6786a289d303f46004479876e046c550825905262b441d98af729ce2a0c9058a550ee204348fb8b1515350ece1d9800c876f0034337829315a219e457b83b38afa0d8c3fc42f995c6046c1d9839909ce2a7412c82f88767533c1d984e702d10ece1d984e715d90ece291826f125a258c499886f01fa046c1df867909ce2a7412c86e70dc618743578751013e02fc50582f8873300ac1df83c30af64f7a1bdd295021903f629c852f0a2a046c3c083b706f6266c5528aa1153a2a442af858700ee24ac499922510de0e642bd8361029e034c4bc888102460f3407d80ff01fa0bb445e810d06e60284a7843998a72046c54882ff00320084041852f077e5bbca618ec086f70bfc00c80210a72020c29783bf06f62ba4560807707325bbc7458ad2873314e41bd8ac10a5e2ba4578855f0b0e24cc46f892b244a140c00683bf0af62eb457d8361029e034c2cf8a5917e60434542838586762fb21bdc5390a5e145400683bf04b20be41bd8abf22ea24b44b183850af60a4c5d693ab0cde2b1c3d5967b0676278c53943858a725bbc55b8ddf0d5e4cf4a678ac686f714bc29c825905f20bfc00c802101061414006807706f65bbc76787950f3a28021bdc07704b20efc2bd8293175a) (q (ReplayFast.packedGroup 6 0x41443158f0e8d3337dc69c46979b1617e469c920b1a020cec1c18df306c2436c88282f7107117e669c82e314b217e49058d011be634e22fcc3611a720b8c52c920b1a020cec1748d8909ce36042b382e107064de42759533213e1cbc0dd89370bf23ab234ac2e30d1303fc13543778c020dda342d68f00191a0e29b88388ccf0dac3334665a4162962328c3bf0c8311ec3d245cfa1c21e0c88b4233a40e08ca2e6c18d05e60a922e4c6690641006600c8f3e8b8b00643f845bf803243522dbc019288116b600c87728b530064807428780320a1a169c01905a50e3e00c838e868f00641a3459f803251122cec01925e5166600c8682869b00641a64597803249522c0c0190c8115ce00c92028adb00643bc454b8032220a2a4c019145913a600c8ba2899700648aa44ad80322052252c019125d120600c8a1288f7006490e43a180320e8223cc01917f1110600c933e869f00641a74407803248f21eec01928ed0f0e00c89588783006466143bf80321f521dbc01926110e6600c9272871300643dd437b803239ea06fc01901bd03de00c80f686b700649344355803248020d6c01903590d4e00c919e864700648bd43218032173a016c01900590bfe00c851325e6054404b42d583560b5217cd1850ee220e2149c019267e056a133c61505e109766e9855a847b0dac50a422f8d2e003210bc90504dd020e40d808282970d540a542118efa05ec0bf8383022a0b7a0fec7c3296d066e38380e6828305040b6d59b0019058e10b800c82971ef4a5b4149a6960032086c571029205940a5410583fa24ca07eca9b14b1029e2d8943681071edc2be84c903361d4c5e787f323f60d8c1ee403f8aa6504a015c01902fa4eea013c3530019008607f82e704cd0066a6780a7007e0efc08d810500322b5c55a945f29de15dc5f589dd0a5a2bdc174916d158e3ee449584fb124223d4912954f1dc1006607e811b014e00fc1df80190b8a17242e680270b6e0084a2f94ef0aee2fac2968083275604340158aa1139a120455f807708f21f9452a86170f865d4c1c182010e1e39f2015c03f0aee4eaca778515077e517c0b1802b0f8624044d9872f0676079a015c163014e03f4086803f2c3a24cc43788df29de14b428282e92e3a029c174810d0dae00ac45a8253072e0d940af809f2cb629ccb038a4282c7158c01f857727561eac07e94ef0a5a140c1df945f0236029c2e28027152226eca1f946d147e24a4455800d04be03d41798bf3031a08044b240fd807e0efca2f803f17d616dc082811b014e00fc07e85bf1072058ca77852d02da194425f8ac72b322bea0b6c03f01fa0efc00c85bf0b6e008428a852d0106194425f915122863b3c6ef9455081a1abc55b8ac104b203620b1c0fd023620e42db81050b8a1a8c01f8ab515322a9497f88f9097d04161ad811b01fa00fca77850317d604140b181551ad6058c01f857300560efc1e1849308e1058e01f857300564eaca77850506410416b9f803e814f03f4a678aff007e0efc1e194ef17d6145457a856312021cbc08d8aad285e24a44558ecd150e1f0c4a4403f805600fc0b1816d003200842b88597010616dc2df80a701fa1944a678211045e09740828077047a3b4417c8afe820b058c015803f0ae2165ca6780fd020a2b0a11ec21104ba01dc11e425d82c600fc0b694cf01fa11044ec423d842200ac01f816302da006401085710b2e020c0538149299e17142db8ecf1d6a12943e686a31da50846015803f02c605b400c80210ae2165c04185b70b7e029c07e8651042205242e494cf0ec60efc8b08ed7229644942068ac70676372c5394163807e00ac11e8163095a27820b1c23d007e16dca6785c502c61a8a11ec03f01fa00ac053823d2b6a12a46ef88090b3108f610894cf01fa029c01f8ed9029217242db876300561e3412e823d15822b0c5638679020a372c88f833b14e508f601f8ed9014e533c07e825d077e372c1498aff15da2bec31383c7047a44f2149c211007e052407e83bf05260cec17f8679248e44241e38aea85ff00fc0a485c901fa16dca678763077e2ba4117910c852703f45428a872c6a29fa12ec5b7007e00ac3c682110292172407e94cf0ec62b5c1498ad515a62adc31391190676372c53c4211a99e084408d8ab48423046c10880fd0d2a2ab2108c03f0422097417f8ed9060f1a6400642ff82362a6212ec03f02c6084401f85c901fa16dca6787630b8a2a64351825d105a27dc8b242118b6e533c22785c5014e1a8c01f85c901fa1d8c01583bf02362a9410886792a721e347df81d52185084607e8aad153a2a44b1a8aa4814f00fc463802a807f533c07e802b0786046c108803f014e2ad45568a9d15321ce46068a91121a533c08d80a7156a03f45568a9d0e7200fc54c85c90b6e1d8c2e286a31072487c55240a7814e0432149c0fd104a2b52053c03f299e00ac1df83c30782029c1498aed15ae094c17f84a1113256bc5ce86fb080e2b1a17fd4cf04220a4c57680a722ea24cc437825300560f0c04f80bf07be24346034293814e0bfc01f8211052605a439c8521005650bc0fd8929148e22acb18960714f10a4e053821105fe148418394cf00560f0c14987512e8e027c2c4893310de0c8c08282532cb60f7c220432384220c1c29085891256248449488ab2bda570c1918c0d14fe) (ReplayFast.packedGroup 6 0x17260be85c883270c140c940c9820203220a5c14b24a120ae0bf87270641209e12b8ec2904b0d8447546f785e61bda3adc2e92371152612f85488b2f58fc2cb46cd8d9a1d6a40ec1990e51205603887288ffb0634069826505551fc63f882148ff33e4c45747f38aa60cd23f8c70501cd1fae08d8b5c8fc30c1c23947d59d6a3b5c3e68ed28f3b017c015478d832a087a3bcc0af0ee51a4607880e300590f76221869107b91dce07180f100551d6e1ff86358c6a4a4a2e4c6090b911b7e290878329f6510a328c2650e991136245844c8ba745fcb6245c585f646222d1c35b2c120e82099cde10265147e37592ec8973208c1d041758076022c110885f10ba475c8f691670b4605d2235c46b1311111630d84ca85bf1df416f44119f763bac05a8f3a81c3038401642f985f24d721f7c823251d0f2e49588f5124e23f403b83cb07de4bd420843b39bd6237219cc38110064b2206dc5d301b50ad66df96a701663c0a0d6c4ff099a19420b5ce570eb61b7c8a640f38c360c82013c89327ad00360d6811b16b600345ca80f30ae2062c0138b4b0ef255ba013c02701e615dc00685c5172903ce0b580f3031505ae0068b9502362d6c0b2810d119649d40698b9314b20b949fc80f5170d03ce07982b514b2482c5a5811b16b62c941b4816a856b003408d8b5b172a06b4592897f11ba4754ab7416b82362d6c0068b950ac606b48d78773056a54ca0a6c361029903ce5ba811b16b606b449e893311be03cc52c897f164903ce08d8b5b16ea24f449988df035a03cc926919681e70e0c08a815f0b0606b42ab92ed280203961b08e1c801b086c07284b90019039610d81ad14ae062c08d8b5b01ca2dd449e893311be15f40798b4b2c4a081c59291af1bfa25fc9268a5881e706b452b818b02362d6c072878d16e9003610d8a570316046c5ad80e516ea24f449589210afa1edc4e783b30ff62e4c39785211136570c5c3800d14b1039610d8a57031615f43db89cf078651a41b1872f01a6226c5c38bbb0aea03cc07284e1088a111c1ad9687088205aa15ac72f0a2e147c5c391ef16d106b619c95a3170e0ce408d8b5b0f3a2e5415a8165031645d449988df0afa1edc3dd81ad0036008c41980d311364be43978b930ff61f545a587e10706296459291af0ccd1f8608d92f917262d6c4e78b25235e0da4333839714b20b8408a84c507520c8a3eac3810b511eee2be86a4835b0ce4419811b16b646bc59282b502ca062c8ba893311be15f43db89cf01a6226c39787f70ff6206c27586831726199c52c84c50706034497690590b32590c0d6479d82362d6c19c833b1696171608d8b5b24162964592836b170e17145c995810e7246bc8dd45c582362d6c9058a59164a0dac3e18381286a58940f981e5129e09e44e7877118fa47dc0c586af22ea249c4518305031a0efc8d781df049a1714054875707322dfa244c55509125bbc289478d927a1de649988df23251dce8d793608a8f0d842be8755230100de1b08036833b34842a38d3e801b067400645cd8b9a00322bac5750019006600c800c8b8b1714006476d945e00320c7c18f00191d7e9f9800c8ea740b40064751aad600322d4c5a900191d36710800c8e8b35a40064347868e00321a6c34d00191ca68a0800c8b2f165c00646f7a3520032362c9a1001915262a4800c8997132c00646bfa37e00321afc35f001912b6256800c8d53367c00646a7a80a0032352c90b00191a8641a800c82df05bc006447988f2003234fd35900191a76b67800c8d33567c0064697ad660032349ca6f00191a36b30800c8d17470c006432386460032343c68d00191a0e345800c841f083c0064195832a0032105c20b0019080e101800c840f081c00641f383e600320fac1f5001906360c6800c8c571a1c006425f84be003210fc21f001917e634f800c89d71a7400644818d2600320cbc1970019085610a800c83e307c400643c395ca00321b1c6a10019062e08d818b1a020e049878b8d18ca0f0c6c48d39116a19920c5c3c31b12062c69c8e63171a14a400687b706c61204350959f28d21cbc14e829105464b8410f8a5904a21a648dd4481831600341b184812b463602240cd71078636240c58d391cc62e3429482e9001a1edc1b1857d18ca13ac1b4839711aa235c46c88fd232a489424087fb0e5e12e49f544819a720f0c6c4818b1cc62e34174800d0f6e2bbc34e868b06b61204976923314b21f9c3b580ff04d63ebc13280d31c411206006818b0d161a742be890b0f6e2bbc35785f90da60e6424084cd1012156c9be844b0b3117e66b8956d1af50f0e97c818a833b1edc4a484c906c615f43be92ed0706045451194690d42567c22383c309c25a1a0c5c18b171a329c0c58b8d01d20d84341819d02c251a4479951d1ae212fc4209142833b04240b0928083170d846c5800d1a7217e434b8a5901fe1a64315833b031a49dc46a88d711b222dc4558921244a492c6ad818b1b1220e40ce82950e460004817418b9a72139c3b883051b0224d40c5419d8d2e296407f8d8b0bf218ac69c8361067649dc46c92252496248446a88b7001a063434c8d8910720a543918faf205e067451b462b801a34043e1869714b21a646c585f906c22bbc1c09625129e50d40f982790c56319469c88b51b1118ae006818d0f020efc18290e7204a))) (q (ReplayFast.packedGroup 6 0xa52581c69705221a62580c17902fa086a4f0cef10702278445c4aff82aa126a57dc55302992be621e86d495ef469c0734af585220cc2578c6ef2971252e7998f8501663b4a1e1c7c312950d861b083c2914f0d84453483d86c220f20cdc3610335277e1b089de92ef0d844bb434f86c20d3a4b8c36112e11a9e1b086a695df0d84aaa487b86c221ea3c6c3610f19241e1b089068a4b0d8429247d586c21f523f9c3610fe51fc61b087f08d3f0d8434f41fd86c207f2576c3611dd105b61b0816c95d70d84765457586c215d2574c36122e12b9e1b095948edb0d843b6410b86c2042a3afc3610ebd1d4e1b087528ea30d843a845a986c216a2473c36111cd2b961b095e68b2f0d842cb43ad86c20eb218fc361063d16861b085a0929f0d844a74ae386c22f7a570c36128512b7e1b096cc887f0d8421f4ad786c2570256ac3612cd11a361b0868c95a70d84b1f4ad186c252da563c3612b410f061b083c095870d84a864ac186c253fa342c3610d092afe1b0927c95770d847424ab786c243fa55ac36121b92ab61b0910e954b0d848504aa186c2441a54ec3611ecd2a661b0910a95230d847594a8986c2440a543c36121c52a161b0902e81cf0d84073416386c2058a541c361213d29fe1b090fc94f30d847074a7386c2386a537c3611c450cce1b0833286630d841984a6786c23ab252ac361203129361b090a2948f0d847894a4386c240a251fc3611f6d28de1b090de945f0d8477f433586c20cd2197c361065d28b61b08f5e94370d8474d4a1786c2436a50ac36121c9284e1b0912485bb142416e967687230d841c8453d86c214f2507d3d12109282e223855a80431dac010421586c20852503d37917d127fe0bf82aa93f70d84b0844398bb210e249dc36128d104be0c6812e843f0d8410f480586c24442363c36120a5173e1b09114892f0d8475743b18f863ea21cec3810b3105de100835b23ed04be1b0825f043d00461b08011214a04bc7b480b51e2904be1b089ff00224294097911d02ee24ec1ce8eb082ef0d840bb801186c204bc88e85cf1ed2387c8898fdd0df6124c7de88950d8e0ec40488497118240ac2ca880500224ed44b5859d080a113c20f88c3221122561b0818d01cd173e1b08f150b9e415402c80b31d62071c1b0812f223a3c54815803b03aa074488b90e1141e221c903840b13f64402410c8211129173e1b0812f223a06ec75889ff0df606c42e78f6901663c522e7c3610c2a11fc073412f831a0d8410f812f06c2180c2fd8a12825f0d8478a902b025e445c0de81d320aa173c44a88890695173e1b090e1140e282c815412f86c2281c0738091142a3ac44ff902b1c3e17647238891123e04bc3178405081a44848848ba7142e119c230855b0f8644ba097c36102362854758902b1c8e221c9038ba706c218740738a151d6227fc50385cf20aa3a04121812e8b9f0d8489087812e2e1edc70f81170372173c88f87e92b2528561b081d5222e0d8481585d9140e07448708185110e481c0dd8a0b20a9284e88b81bd20a9283e1b083252055282e109812e940f0d847b48f15140e0d8410f81d506c23c545038361043e06ec1b0902b222e3c5401d905525865262503c0b31d61280e20287da93ff0d8488949fb901244824fcc0f5032127de07f825515360dac951483b86c220ea079c50901e5262615582ad0e5626224f9c361270d1fee1b087fa93d732ec1718d3693d3309c61b8c631642305cb8a8c5c93cf097c0f149e59d4a3a7c22c8e4093c71034844498d880a26323ebc46d2ca913be27793d48e3718f45e88ef08e2f1f5c0af46a98e361c5c35485c893c319a42d643c38b7a16d41c483c284eb0bdc1bd8275054d277e2dc85c70d4625da4eecd4506411246248851293b302cc7c045319d6e449c206912a81c30d847ed407b81c214c403d49d18a5e5aba449c20122fe4fda079c507099a03ca244d2b90912224a4e7c50f0a16571c25049cd8a4648b24e0d2831d9926f608b81dc81db4c0c99640e181da0382248c06927d2124420142df87060b7a4ddc35b1031177601e85dd08b247aa16fc11505bd26ce2bd847693430d8478b499f831a05bc0f1499bad8e50d2309c669003211ec30946a78d4e0d8c377498985e609f24becebd12463aea4bcc0e912e525de0bc817d02c525c6af2855a92cb3c7c78d86d91e3925662bd866f2d0d252e8c288130cba0d6a49bc3831f8e045451144c5898a0c8a49ac2f71b8d1fee2be87fa925f0d6c408490d8f4e0a743cf490b818221ac496893c869f1a14334865d02c5051e1b08381069e051a482c57701ea2f6247cc36120f523ce1b090a680430ba4290836b004123be1d38dac91d7153c0a648e599220b9c5af413786c204da0a7c361029d232e6ec855a918f409c8228783207d22e61b0962491330efc0ef4893a572556a441c5010a0a01ba0cdc19b042921ee38686ff043d1e2e1c390aa804303fc1cb91bb11aa236446e88b7124248948ea82c10f1650bc2ea80208d93148cba196a087bb4bf436483dc90ab0d9c42a452590461492434c19703b91fde171925e8a4b1edc2be85250fed210635780d8906b58744fa86669067158c50c482d995e0e5a0d6ce610359190673086408edb097c3b6418f84be063a15cc56705711a16a3381628b8b18e42e2421b84361a12252c2110949) (q (ReplayFast.packedGroup 6 0x1814944893b1a22142c26784cd01a60afc3528825078a16dc24496870bf20e6241ac11b103a1dc408b8d150a4a30c412b83c11a320bf4135816116a245bc49689630a460e043e191f70d5e03643718d0d0cde110cb728716903b046c29283c1022e0bf468b8839103a33243e18a27130e1424944481d8236149461882fd04d605845a8916f125648944908927116e2a3440e930301a21d6a292c11b05fa09ac1e08d19022e05845a8916f125a258c49388fd1a2a103c25e8c3102362f74686857b12a50f0608d82fd022e149420784bd0782345c948881b18620554a8243c18236045c17e8525097a103c2be826b02c22d448b7892d12c6249c47e8d150f020f0464193031f8e027c35787d91a1a254c61843c182360bf4135816116a245bc49592250781149608d87b70afa0bf4135816116a245bc49592251242249c45b8a8d18624be468b8525099e155435285b726061c5c40e83811991149608d87b7179a14946648c310afa0bf4135811702c22d448b7892b244a248449388b70f0224dc40ec11b16a2320c07f876b22ee0b9c7d7836d102b1cbc2dfc0d31571149608d857d05fa09ac0b08b5122de24ac91293cd249a345c64183c1a5ee3eba08bc11b151a045c2928d190afa0f02292c11b022e149468b816116a20bf41358a8d0f920de440a858119064e9c2df8d10902b046c17e826b0a4a345cb0e892b244a248449388b7186205845a88cc9102a4c0c64184c70e460db4038861d1039205612f818d0ebd045e08d81171a1a097c25bc307045b063410f411782362054207816116a20bf4135916b04be113c25b85251a2e24cc4378927116e30c405487d90d5e063410a8117045a08c414a8c8326060ec49764117831a097c05f90bf1ea601c408b821f0dfa1ca240ac11b05fa09ac2b185611a3259bc686452582360bf4135816116a2148c546852509ce3464688856322d624a48ca8823124a11bc397874b09b6185c0698ad729751a263258305031a279a204c59b17a62b0405680de82971b5c185814b07024c3c2048b6d0b02327c45a8c4c8b030e04987894f117207f43e1877d26064bb4b03904904f6160408b86cb0b2e5b4c434440987024c3c3c0814b0f8609ac36b830b028a2264367899b135647dcb0e809f0a061d944958933124221bc2048b2f1826094ca9180bf0c3a2052204d61d1256248417281fb27821cbc60d8b65116a31121cdc253106909ae1cd8cdf2416046c1cd8cdf1a2609ac6af86890296062c4a78265081235745b382e919321dac4fb8c4684d7046c1cd8cdf08123574689868916ce1f240a2889904d6326244cc11b064e581c41c468987365c8466f44098236311c689839b19be482c64c836b09ce354c3b887c3157a094c1c091f71172253c65394350cd209e45b393e305c603fc3dc8071031a0c1444c439b8236344c1cd8d5f157a1a240689303081235745898145126b154c3adc6a50b6d102608d8d130d124c0c04f8abd070604541cd8d5f09ce0bdc49a8d53076e06642b3818b04b2311c1c187b106760da4b898a8311aa235c7ec88a311562adc204824e8d13046c1cd8d5f0616344c3ad80eb194e1a246ae475b8eb6326212ac33b29ce0954af9475b82362d9c68982e306ce0e6c6af833b24ee1d6c46b8d5d1156139c6a993e32c2e37bc39780d309aa0c1455a896f05590e6e08d8d13157a398c0fc92f916ce062c6ae82e90a5209641cd8c9906ce098c3b580ff0ffb46ec46a88d90e5e22dc91282c108071ff47d7439b8236344c55e81f90316096497c8d5d1cc62d9c17487b726064bb404f86af188e0da41cb88d51146093c0cc839a828b0bf4201816101d64c3c52e92cd233a0d943448145067631cc4c18cdc828b287c64b814518e5287e1728a1f1b36337250fc2e507151a2666f8c992c66354a201c2fd081e1a242018a1e9623046c41c80368d0b0634342440382361e043e48b1126060e0c3be821124ea04543c085530aae15643e186a51f520bcc1d48fd308062b5c17f80f50a7d2c4e08d8b11859e20e428f812e943f326459782e92d42249c494892b11fa22ac4908b1118e61f0c1c08c130152287c9e09659192d2c46b1880dd192d1a263448b670eb6337c135c94f04ca03fc3b582e504d6311a3adcb6701fe14a43b582e506760d9c8d2875b1bde235439780d315cb22dc55cc65105811a263b582e52c3a07ec499873911be469434480dd19b91a264a7826515722d943448c4495730e0426485772cba2b9233dc33b1bdd103e20782fd1a95103e33d8d490312103a422c7b70ff519ee2078bb10236343c55c8d4f16222d8c8ba893311be24ac91282e9081e034c7d78c950cf6336c4228c429623398c2074ab9a5f2103e55c84e71aa25ac4a17811b157235445888cdb1a1e24cc46f840f192a0e044ce930f1a9a310c5df8b629573046c6a785211aa22c4466d8d0f0ac650bc49491951572352439c81fb0dee325255ccd511622336c2c18ab90d2616fa588c11b1a1e2c4c6a78521162250ba589c11b1a1e329c5b196a1162324cc46f838518852c3e97694f52605239608d88e4961b0da454143c981fe0f22023c047043d2c2e0c68d82869b1f0c3b8834d07dd2c263db86988b7f046c4a78277117207c41c087c3099215dc4b88a270d4a5a142db85be960f0cec50c4b058a0a14441c7481d903a) (ReplayFast.packedGroup 6 0x5a8449488ab0f620cec4a680dd1889052e1ef8b1c8293045c1298149022e0da401082fd04d6158c1ef92a12a66145428b872f18362d920a4c11706d2008419d82fd04d6158c291825326c10086041822f022e020c1ef8b6d158a31341b48021193e0e0c1298149072e0b8417483b71ac9052617e826b11ba47548ba893d1ab21a4c6a34021822e094c1ef8b6d022e0b8c17e826b072e008446e8d6523aa1eaa041c0fd0106045c67081491ac207e452c876b05ca052c00680eb1aaa2b247318d628297020c0a48d610a52045c07e8ce103f229641b3814b021a295c069867b1ac5052e08b80830292052c6b041f9810605246b0811724ea29740b2800d029709ac174814b1892094c3e383968297020c08b80fd029633820a4c083022e03f4670814902970da46244149822e22cc135808301fa33840a48a59194e0034b8a92f91ac5052608b88b304d6020c07e8ce114ba270c0068d630a4611f4950410583f2339207ec3810f860bf49878083022e03f4006814b07de2daa07ec11705fa09ac0a48083020a094c12693cd1ac65a8449988df241603f2126c11704d6020c6b080210cc9041608b82fd04d605240a583ef045e35942c082532d42041464e41498106045c624814b07de312a041c11b022e1b5c041825d0fb6052417180ff05fa09ac291824d081e27340698697188257c417c88411899103e08b814905fa09ac29180832d3e2efa126c11702920bf4135808305c61f6c1b2926082930bf412e8381261e05245b08083022e2c741b587db0f861b5c13584bf24ba24f48998b6b125a206c3a389632ae22db20a4c11b0106045c3fb825d07024c3c58e836b117207cc0f2894f0fb61b5c4fd893b02ca0a44135814924ba2db417c8b6b2ade1abc49388a3160a46c4126425d8ace09742078b41022e020c8b7893311be2efc611440f84ba1fdc29b80eb0b3605841358c2319ba027c4fd851719b2510c49388fd2a6a122420747f784ba07f4538425d84ba159e17e826a84bb1f6c3fb825d022e020c1b3830b24ba35942b388328fef097408b808306ce398c92e8b6b05731fdc8b7425da5f2097408b808306ce1b5cae982b90b1624cc46f8ca7072e0b8c5b642b984ba157c41a425d822e020c1b38563160d020e15c8c130572020c63983810f86376c9878b2f05fa09ac08b916f104a327c9488c9d0a460ba410b857d124e23f412c8a410dae1d440c686a506820e74464809f0b6e475c6d4840f097a0d2ca3e843b04b9209608d82fd04d6045c15c8381261e2cbc8b7892d12c6096436b87c905f21abc99e86e31926256449d8693078a034c15f8c9681070bf4135811704b20ae41b48083192e45d428b89332542237c64f8e63072e4be44128b2e81070bf4135811704b20ae436b80eb165e148c8b792a11266327c46f8083104a0e5a41ac4e71ab120961748c9c903b19e400847db84b2045a15cd1d305711eae27396ba8573045c13586d72606297412c82b90f562db43db89c30afa4bb45b586af286219bc3fd872f1762034c3ed889b2d0e53d45b247ab94ba0ae458e826b022e55bc49988df252a482c5a042b984d6045c12c9303013e08441c1877d0a4645bc6d48927125224cc49688a3115621bc4b1882510d2154c3d587c31f522b5c069881d126e308c06880f501e23f4c41a802d0b6e0ae415f8085081e2f741304937867659ec0c6866f01cd207608b8c4d19ca0da417980d1031a1a94413881c90d309ac08b825922de24b44b192ed0d5e1b8c33793032416523c44a4835904a09ac08b916f1266237c6ac8c45252a482c66e482584d6045c8b7892d12c624ac91289212606096436b87b7138615f45d892ed01a61abc371866f0ff61cbc3ed889b196e5a1ca7a8d56903b16dc2074567822e359419d8ce28a4b0cec01b44858172291a23ec25318910f0628e85670ded0d5e28385551b922bfc713411786ae045c0a6435782360bf413585770af60d5c68683c1081e510c49388fd08fa1abc9ff80a9186111f608d811724ea320c2bb8d1105fa09ac2be8d1908fa2d449d38d170782103c2bd8d0d0aa652ec68a8bdd186111f608d857b1a1a0bf4135857706ae0f042079443124e23f4494843d0afa3464688855d0aa6045c5478a8b0232166c966809f1862332499a84852a6a1ec41f9847d0d5e345409f813d2976345c99995c50f450f0608d8117151a0f045a8859b09132f4c05680df06010f0608d857b1a1a15f468c82fd04d615dc6888553022e49d464193a71a2e051c90c8cc91a2a1ec433c8337097e1cbc182818d1f6a3fd208bc11b05fa09ac0b08b51022e34548b7892d12c60f0468c85251862095c24485510aa615ec68684bf267a1abcaad849902aa14343a38d6a8913046c08b8d150a4a30c412b83c11a320bf4135816116a245bc4968963103a12242ac87bf104a24ec06984e7106a344435782bf0dc60f144ac4835823624ec06982fd04d62a3427386a501c634442db82bf25d20f141ff84cb0ddd209608d82fd04d62d448b7892d12c634545468d0d097e4cf4357849d015a02bc302c691029d122608d83c11a3220d466487b1103a1e0408b8d151862095c17e826b0ac605845a8916f125a258c49488ab151e2a2c2448d0d0cf24cf439887d30d6a1acc2ea84e71a221cd49d9448982360bf41358117103a1dc42928a8d0886)))) (q (q (ReplayFast.packedGroup 6 0x138e2b484e284ab0da412a417782fa05da277c56109dd147e12f86a8894f147c41c43dd894e0f7216ad2ab05a927fe5e68a8a84eb172c13a45a395a6168a2e9c3270ba527462bd8a0a928f1dd44e843c395a60f0a2d6cad30b591c6e3258946829308440a4453f864e1c6a25ec17913fd101620284bc886f101429f43e3880a0f8a1f4c40507d10f9620283e4804310dc010442f885e0082218c4310041128e2518020895712ac010442188420082211c42300410f661ec8020883b107401044198832008220bc4170041193632680208c931924010407f80fe008231dc63b004118ce319802087b70f6c01043e187c2008231fc63f0041191e32380208c6f18dc01046438c860082214c4290041106e20d8020884f109c010442d885a008220fc41f004110ae2158020884b1094010452d8a5a00821fec3fd00410fee1fd80208a7314e4010498f80ee263a085cabf02152216b50852301fe0b8c4424bdf831a0ab2577d2f9033912b62568aee97b3059c44f412d825a053a5eacb651d9d041e2ac8f93066501ee03d810697731b5c41c46e18c3e1ad43704af78a0e56e24c4c7c90d01193e3278020896b12d401048bf833e2bda3dec66f043d1dee79196991ee91d767b68f1901663ada1f3c3e71f8115d63bd851287cf39ac05c8eec803b398c5dc80490eba0f9c99c93630aea1ef407a931d003a26223aec57d17aa01249b692130eba22fa5eac21926da3ffa5ddca59001a0b8c1738832886710cc0108bbb1d192eae23496548f2f1e4c3cb4b65a2a210348a149758a16057a365cf251c863ca4254c43317550b5617b837f2d7a1df419395f504e225d441c866905ee0b54ac38b64869f12a401043478d960e0c08a8745068e185c1aa86eb02724d3414d834e8acf2f4c2b387f702361adc59f4bd383162f3e58d86b7126d2f365c8833b16912f2e006926103152f2674c909301723c32342c25f0d092f1e0cb821e978b33046c68b9121964f6229dc53b00411c4e1a7871293bb0dec23d89dc97870c141524bc1893a493c224837b21d12efe3c98838977b10cca0480208a6314c42444a5b94b600825ddd0b1081a42da54eca47092d1e5e3cb81de948f2a740598a46886b10d40104bb9a3f24db40c84bb78f8611aa258c4b10041121624b848514992ed61518bb3843e17b45cf4baf873212825d6c601281d21164228838914f10cc453802092fb25f475c4bab881a00825d4c38326064bb42db84cf14452e9e220835b144620625d2c0031c4e0c3c0724ba386c6087a5cfc21f2b1a08525cec33b2cf901f603e80209737034c0a74b998546039a5cad18f1cc11eb63d68735066d2e4e3c08305031a0ab439793d7181a0f3c31743f587ea23225c6c4cf0b39065605685b70d220654345893b170f556407348a5831a5a5a1fcc3f90041093e35b916f114a093a0fac89303ea5b525bfd73900412dd60ee861d25192db6069893a96d7495c01048c596d602cc78d88c51e392dae7b888c51edd2596357896501663dc436c8f6e96d325940598f72952327dc15f8b1485633a9c74b8ebd15220ac4186838714d52d9e3b886d10da62d961bd838e93d30a34197411b823627a24f5c11b13d52d8e08d971685f3046c17c419d823606725b0c11b2d09238e08d88e296bf046c6b54b5d82363f1a5adc11b2c6d2ac608d8ab09567046c5594aaf82362aba551c11b15452aae08d8aaa954f046c5534aa982362aa254fc11b153d26e608d89b8936b046c4da49b7823626da5acc11b192128f608d8a3c9473046c51c4a3b823628ea5abc11b1a352d5608d8d2296a7046c6424b518236348254bc11b152d2a4e08d8a929697046c68f4a9582362a525a0c11b1a592cfe08d8d26965f046c6954b2d82362d52592c11b19992c7608d8c869637046c6944b158236333a589c11b16ad2c1e08d8c8895ff046c6984ad5823634d241cc11b10712b1608d8d2e9583046c6a04abd823634f255cc11b1a6d2ade08d8d42956b046c6924a8f82362d4a546c11b16bd2a2e08d8b589507046c5964a7182363352536c11b14d929a608d8a6894d7046c6384a418236332a50fc11b167d27de08d8cd093cf046c5354983823630fa4b7c11b1841256608d8c3292a7046c61b4937823630e249ac11b187521a608d8c109083046c58d48358236323a419c11b1a7d209608d8d3a8fef046c69947db8236335a3e3c11b19a51eae08d8c8a8cf70c1c073895713c219b2332cad522b9166e08d8ccd190e0db461a45818236373c6a14205840a00822b3c5172685152e0c682f3055912fe1bd91da891310cc010447d8b7205e42e5876313fd103e2a885592bd10fbe0aa91328103020401043b79fc622e21bec37d04e20cc2143d2d5004109ae24b8eb7061a3a5212ec18d03c5058e12f818d08f2058a126c383022a097c179818d03c604e42a541f985e60ea41aa414b84a6199a0a2c2e92531045e08d8c3c820b087410a80fd8be21a8a041c2d30026224a010c08301fa00845388105004203f461180fd07be00845a0808305fa09ac08b96a11266237c538814519c6052456d8c7282930e0c17b83b6828b03f4010808305fa09ac08b8a71028a1b3c1cd8c7326064bb40688934804300843d8811706760bf413581490296148cb8a82890e5e07e40418c4b050e304a0fcc02105fa09ac08b81490296) (q (ReplayFast.packedGroup 6 0x4c0c5a483a9027207d47e982e9098a058c981838301a21df45ae88391c2e0b3c2a98195265513162628894897f23649128b9b02411256255845187f210ba13ac18d0b8a085410f866304ea11e2201c25f00190ed6074893a87670fec21742df8ce6246422e85d70dcd043e092927f021d06ae29482e3072e46ec46a88d911761cbc45b922508060512087c2fd001a0964171839711b2489449088d5116e213c09280ff035601c40878d030a521dac7d788152b850a06069872f0ca1043e15787710a72193c2738cf90a3a4f64069818d060a053c5f481df0a9e043c03541ab8f7220b428e80d3158e33e20cec3f9093d062e2969584824f249c49588b712420a549a38d92824b0034072c25905720d9c17180ff139a034c49d836b06ca2b5c0a785770afa45bc4968963125624846178c25184e4cf498c86af0e8e30b204bc64f010714e41fc8020801b049c072800d02c20c02006c083070629641c08365012e0bf40c5800d0a460b8c09295d507165a32092c09701060e0c52c800d05c60e041b282fd031604941cb83b31a11039606980e901c9049e2be814f01a61fd40b080e5801a020c1c18a59012e0bf40c580ff05c62732041c12704224c0c041857d0f6e4bb4072849513fa1d6a072c0e5024e4c0c04187b725da523c17e81ab033a12ea0d8c1b105bd06ae093930301ca020c3db92ed291e1abc04f82fd031606740d58ceb0fb233ca0d5c1272606020c3db857d25da0394a47819d174a4df20cec21b12760a8c5844083824e1df4072930f001a0bf40c5916f125246540ce80d30502020c6848ceb01ea0bcc67d92e126660a443098d0681070ed4140930f001a025c17e818b22de24cc43781272606027cb2d80e524ea06740a182110efa045482c86a501a20b4404185b709760bcc0c681ab174a2aec10a80e710723f648fd8539097d0ed607281272606025c17e818b261e00343be852304a20ed40fa95d5043a19bc5ce43b5ad1a025a140c0e5024e0674108877d022a416406882d101060bcc0c681ab0272132c073419d927606720f3c1e704ff1cbc2a5419d824e4c0c3be80e503ea06345c3854a824f039417e818b261e0034291809714b2049c0ce8d09285e24cc46f8adb185506760938097261e003452c80e525222dc46834127812e4c3c0068a5905c603fc17e818b0a4604941288253031a06743db929101ba2e8c862858912562484912812700e250d45ba8c6a833b025c9878a59024a0bf4006818b2e2a5752092c2fd001a025c1b382e31795039690587c306160bf4987800d012e2964a1a82e3024a4f3413f80e50f92025c17180ff05fa062c2918c6b0ed6067462f91750abe48bca58892712562f841a088b71242232494688972b8509fe04b930f001a0b8c07f82fd031609441298c6b033a317c2af922f00e20a0430e8de6833b15f417e818b01fe025c1718fb90a5a56148384125a61e003417e818b14b2025c45c82f9024a221403886690f8650d40fe818d033a027c0af863d10721e5c582419d929e025c17e818b04f21b24069893b0a4650bc49988df15b6314c35781fd0fb2316c1cc96590326317c9d38c6a824b025c00682e305fa575463680e586d62f2a04bc0e5021a025c0b2854f01a61a7c26487f708a2295c56040e5812e153c34f800d09921fdc260827f0f8e062c28b83b515821ec40928b51033a2cbc25d92d101ca0c5c1888e0b1c4e0e0cb3b419d812e13243fb818b0a9e1a7c00681250d4a06742aa84cd099e141c55185b7175e1d5c34b469f82c2241a092c93b01a6062c04b84c90fee0afc1e283b515821a7c39c88330e5e45d449592250a2e155c2aa84cd09fe2a8c4d985f90d0e132c40d8a5901fe049417081ac9037476c30492ec8d3f2db444d43b58316025c26487f70aae0ed45a886991c6624ea1dac09709921fdc0c5844f033a1d5434b4097812e0ed45778a57076b2b041da81650a6e0434b9f80d30fee114693a88b314b22eec9fc8832876b0ed404b8ac104fe1f1c0c5819d194e139c00687f70a4611440f343b5812e2d44560856904fe1f1c3d883b505fa062c0ce8ca709ce00343fb916d125222ac3e984518e5e1a5a1dac2fd15821f3404b8b510ad209fc3e387b1031606742bf8ca709ce00343fb916d0986009c44d8c0d124e24a4228845901a614e447e9327076a0c443b883010d3e144c08a81531e0e3c843a5810f04f91a7e1f683f9165e37a449a4613831a184a34bcb51127a24a48ca818d060a1dc4309c5190c2314e432787a4812f18442bd8aa30d4a27ec49d869302c2059406987f7001a062c8ba889b057e24ac39783c5244a1a7c56093331066184c223904f26ca274404b9475080a17e48fd81510a7211ec28983fb06a9184e0698aa30d22184c52c82d1a0b20e0c1684613954603fc91a87710a720ff42ce46118af609fc0a780f50fee44bc2bd814f01a60bf40c5889b0e5e0afc1e283df001a038c9b291c10122082c9818a59065a03fc15382e1139909fe90587c305fa184c4c38c9b1de21424308827f0339184e17e87c3129e184c41c8b030339184e273838114b24c3c00682fd0316148c40d8ac1285e24ac91288b90f861d1c33480ff286a253c55187f704f20c140c683bf03be01c4091875101a61a5c8fa82ad03262d442a7872f0f2a30343098a0b80fe1102354c3f90935) (ReplayFast.packedGroup 6 0xf2c086810f1072313c1b2893b18ea2b5c9de80d887970b440c581b106b20ba41bcc0d3111603d463c43778516062a1acc1b1031631fc145c2fd024908f61fc84ab242107e6183874e836307e40d883770af60b4417e810f0a464c0c04f893b060e0de40698359285e0a2c67a83cb096208f43f08cfd078a0afa145c2d103160bf40879303013e06c41bb81f9060e0de449d80d306b2158c174828b11010d662bd82d10a46062c6858cf705d227348b784f9124e0f2c47e84b125ba120a0fcc1b106ee0bf408782d1001a45bc4968963094d06c617e810f03160b440fc8359001a2d74339825922de33b4496857d12c606c21acc2d1031607e417e822f19da043c291942f126621bc981809f184a0a2cb1641f985a2084417e810f0a46510c496896306b2129c006832305fa043c1688523288624b44b184a7001a0454108838304be1d140fc44a785fa062c36b825916ba20e4167855303610d66168818b05fa043c2919443125a258c2be822f001a2d7412c81b083170d643ed822f0f6e15f40c589e714ae0e0c9818b5d06ee04540a7810f013e1abc51194f51482034c3ec84cd15222c941e28399092613ac477435994e20bf4087835901a64ccc06e8b1486b3062c98183830ce6003417e87c90efa2b5c16784a710e207d410e428b80e209320c5c2d114e229ac173876b0a5212d400684b9247e062c3ed857d0f6e0a2c58a852d06b10a2e16882e70ed648fc0c587db01fe14a453491750abe48bc493892912562f8447d89210e4645dc311861f0e5e1ccc26a86990ff62904337828a8317062c16844b5897229c425a822f0fb60b4417380ff0ac64fba25ac22f0fb60b4425a810f03174e9c0c58577162912d62b888290969062e1688529285e4e9c495818b162912d625a8b6a803b10bc00e80208d2f14b460d468987fa01f421846738efa1b5c3e482d107060bf45af810f1072148ca1782cf125a154c4b181b104ae09644b741b1a606523c35786e3029e19bc10e80e7051a06c2328c2fb0eea04541c192e10752057c316c1f5098913ee291942f1256489449082e927821ce43d184fb2c321e1a310c5390c920bdc89f45ff88861aa22e2c04907c9147635789ba825b15ec09689fa85eb0bd44bc42d187be0b421d3c37900190b461d38b4f05a2058a1d3c2fd143e049459582d1001a26bc1918a1f05fa0b440068125165605245a68ad705fa043c06980f526662d1a191c77d07065b1c438834685a30bf41688b4306462d1421e810f0ac2162c49388fd0daa2c62191ca1f024a2cac1688b43021e158436b89af06462d3c06882590b1624b44b1933d0d5e1df41c1930316ba07d405782f703290c8e08782d11686287c0928b2b135e09643db81150afa4c0c5d492ed013e4df424986d32dce053c2668323009a0e9a168c2d109730bf408742d1943e09642bd844f135e160c0928b2b2606027c1bb8b4f0ac655bc0688b39124e23f40a780d301ea0b440788b470c0a16dc44d82bf010a2c645a2873d24da09821bbd3030f6e2c2449d92ed291e0a8c10d42738d1200320fdc3070019058e117800c824b0f7c092413b81d21b12092c10f027604940b184b91699058e09d8125136226b4087856309ce2d1c28b9175125224b48ca89630ee207ec0068259060a06341a2816316861eb406c86790c261b9c39782910bf6009c19b8b930bae49c20b1c2af024a058c09d84e7168e0c140879175125246542b18517031a0d14b3b81fb001a09643b8892d12c624cc43789af136226b4227893b01a6515c44d82bf0e3a1cac39e87cd04e6274437386e30a721a4431086af079a103405f80c1013e021c04e924910be2d14358893883f704942738823168e043c12f89250c961c6c0c6872f0a721c4c01383072b51049609d810f024a22140388689021e04ec17180ff0a463ee444281250dae1b2406996a1124e22dc49589211266237c56d8c2d0ed607ec946872f0e6e1d341328377058504ee28e813b169d08f61ec84b108e504ee08781250dae03fc1718fb90b8a342c02e8cff0aee03d429694c923ca0f64397823c80bb22d43b580ff05c63ee4291857f098645d409d8927125622dc48789212b864a3439d85ff0c5a2504903922300ba52bc16145c5821e3ee429c871a8a3b08bc0878125001a4be45a6925924b904ee28b813a89730e6c58c416381ba058a11ec10f01fe0b8c7dc852d2b0a07ec495893d19d906ae38d800c82c7058c17181ab06ca0dac51541ab82c60b9417181ab07be2d320d5c10f02c60b8c6538b470a2e157caef936082c706ac0878163047a2d1c67f822f024908f608785171b36085c1b5800d045e30ba0d5c10f035629f411e8d9a8357043c0d584b9168e5a8449988df12fe309a25cc10f0ac64ea46cd94b106d62c641288365001a043c9d3851d0e8a12e228ec2af1f9106ae087816382c24c3c1b28d9b140a27ec0b4410f82c631ec4fb810f1a060b943b581ab16920c0c0748e630d3e21940758d050af614ec67c94c519d106ae4fb8c2904a6058c63d927f021e06ac681410f82c631ec4fb8c2924fe094c6538b49109e14e438d810e82c729745a48c2901a2058c97c82fb0efa2a0408a8383260605249708fd303ea0ea400684c5040a121c0ca8cf0898b1d5c1bd828f06aa1d1c32e80e682c70bcc681877d150227dc52e81150706))) (q (ReplayFast.packedGroup 6 0x87c0618e671dd602cc79d80911fea177c01d809d01be3e7c0928ff303a63f44ad58fcb019a0a2c7fb88d104260abc4988fe0851703848bf967906161fb47f04125911e233c0368eeb0602030c73380b31e7602447fa817d0db25afc7fb8ffb1fda0134404829281bf0c0477580c31cce02cc79d80670ee5030e036807b043e3fd47cb8eeb03aa06ecb948ff31f3e221c90380c31e76037ca4840c380da3fd403d821f03aa3fcc7fd86d91fee3e5c7759729111a1d04070948f06160d043e68ff906022bec4048af480f7080c1058fbb11423fd40e78ce680db01b4208820300da10441038ffb1fea00347758f970076038437c8ff70caa01ec7fc838d089e17f40fb830080f7177c3e6867d034901b6006806d04be3eea036c06d031a0944006821f0dd63fea036c00d04a2228403d809105163fdc02f806c80f7082c0e7812480db0944450817d043e030c03d806c8517094445080450601037e79d841104063bac0438f970076081c7fa85df0166459c733888f10c2027422785fd28c63fcc12f81bb001a3e7c36c82411225030eb6b80c3012220da061c1191f2e3bac0be802d01860a2c06f8f86851700ec1f5407b8822228402f8f971dd617bc024807b001a0c1ca318129290a3fca03dc049005a1b5c36e8ff31ff6075ca399463084e1ab41b196d700f620e20d8c64d001901b67cb8ffb1fda1bf437581870bca3fcc0368ff6832b57d4068418ba91e12620b5c4810b4504960b587150019043e19780d0821b192400640d78c6e0eca068c10d05a20344092800d01ae0bec0c5810f22de24cc4378195148224ec4b78257036106560ca8125001a0964168818b021e45bc499886f021a035c17d893b03634c0c970809f0522596c1024195824a003412c81b1021a035c17d80d114ee0a2c29c8981032a4b82145c125001a0964168818b021e45bc499886f01ae4c14b2d42758aa2053a0d8c2d10316043c8b7893310de24ac91288f50a460344086861d0c9e01dcb2d84152aa213c4209808707720f1401e812307e20274069885f299624ec0b48a751085035e08688b301ae034463a857b024a0034535825905a228d45198a31021a043c291916f125224ac4999195244a21bc2738305031a24ec63c80d30abe0d1415f94572cee0a443b7872b13a2181402986112cb6554491a83cd010e03ec8e7412584be034425b825f01ae043463a8a7704e9034608682d10316043c29194431252465409282fb09ce034448a8a7c81a3062c0d8810f024a0434327853905f626040c684e705a2148ca218929232a15840688361184d03460c581b1021e0494145810d0c9e14e417d89810eaa063400682d10a46510c4949195124e23f42b08af901a20d861a28195821a0bec3ba811526060e0c1d4862c81a3034408684e70eea33bc981838303ea02bc0ca428b8c420432092c10d036214e406b8c0f0356035c09282d10316043c2919443124e094c519892d12c624a48ca88fd0ac204340d8864f0a721dc457c8c7725f20fe4640933d0d5e368c2738305031a31e43d283450e9659dc13e80150b3906c6086828b244a24aca3681b085170b4429380d7021a062c08794431252465414584e7060a063428c8c7885170b44092818b021e0a2c006825900ee0d669828db6851704340d8825f06b21874168852701ae0434a218929232a139c182818d2ea21464145435985a201dc293812506b209641b0818b021e510c485892b08b227ba1acc10d06b215840d8436184b20b44293810d2e1a06c21acc10d0362003412f810d0c960b4403b852701ae510c49588f5082a13c41e283c70b0a048c17080d32ea2532c145c27518f1049608681b1021a0494325800d0c3a193c14587db0cf215a4a7e825712dd0a2e16880770a4e035c535810d1062043c49e892b11ea48947278415078e2c52092c1250316043c49e8929232a0d64397828a86b3043406b8a6b05f61dd44a3861316290a2e0868c0d09ce2c52092c10d01ae29ac17d87750a721e944f3865081af0a2c06b82fd021e0b44291810d105e1f6ca17892b244a03fc273871b124a2c5429c872f246a3034069835881af043406b88b30249035e006810d01ae06c6459810e81af0abc168916f1252465406b87db13ce04343aa84e7060a063458a8c090ede0d843098a4081af0b448b7892b244a24a45348a6d01fe04342738305162a06c491a80d301ae0d6649d8a4083630434168830509ce03fc32781b116da043429c8b150b060b448b7892b244a148c548812311360f141ac41b185a245bc4959225021a193c29c84e7162a0c14494852314d229b407f8a410362035c091889b06b301c439789990869035e3d686790986158c45591950a4615fc06a80d7045e0cdc26b854309c61ebc1e7833d01320fd2117c0d30e5e2f7a0d8c10d09ce2c542c183c503222a443f78026831722cc086c2d103160d6417481b1021a0ddc6408a330afa08bc3db8a57001a043c12c916f189e24ac1b28921244a2ec40698cb70e5e462c33784eb0d061474a18410d83160a2c086835903160b4417481b106f2062c0d883cb04a6303a1e5c2fd021e06c4168818b06b20ba4294942f1266237c49d8c751256248449388fd072e0d9456b814f01ba154463c84fb278208f43b284f726ea31da086c35903161f2416882e90a5206c4006837704b2) (q (ReplayFast.packedGroup 6 0x3cc4b84413843e52e4897917f08250fd6078815f07ae000407a83b1043a0f0c38186fd01a212140fc9655091214c41878a0e87af038c078800107ae057c1d8818d01ce5b0c3ef88010f7e1f0c41c865f0aae057c1828b950b6e0efc0ef83f506aa132c2f784bb05a10fd61828619252615d43ca8c0887af038c078800101ea056c0a196c302be0fd41eb841502f205f4073441582be5b0c0ad814301ea000407880e307ea0f5c2db818d01ce1dcc033841510720f7418280a70b8617240ef441582be02440ad81430ff60a44198912f0a12224a208c3050c9e077a1ebc20f07ae10442db841506bf0d7c41c830517290d7e0bf8b010fce0d7cb2a81d305a1105624684930ab6104e284881888230f5c209821b09761042209c83907ba0c1412344118666034410d8683174a565c2ad43f58002056c0a196c302be0fd40c6821501225624198837d050656ca1fac21d043e024415194b9231645fc1eec74710710f0e4f487f0875b193c21a418b8cda062a18fc8390a72463215dc7990f224f9c248424397aa122205cc0b920ad00060788000832f420c46190148003065c0af815b02860004071824301a200ac2db83b6832f0fd41e1815f02b600ac0a180f50002090c068831f01220f74b7580b10f3a014c03383ad0962065c578821f10f61bec76a4197896211841f481970d1a17ac37d915f1c7a44e48219063256622bc15d90d8875b11d41d682790a3d0fd60af831f0d5e1b021e1c15f02b6050c000824301a217e41e1431f8002057c0ad814304860b7645c80d085a717640e142438616090c53782d31342113c18f88f905220a3450983f51509090e185844f04863c8c16e907d062a4334148828d227640c41fac5e303850b7671582d3812244ba121c30b07ea02441698243225d0b4e04880cd05a60a0c03382dd225d0fd61898311061a0c3c227802b1bea3bec6fc906f05220334146908d01ce40542f182830cde0c1c01d80db001a459c1c3888f27ba21843e7809d010a0234016891100ce017c4ae93b8805705fc0be8ad301a20c7c01580b9861e0c34837402b82fe05f456980d120ae0c7a000c15b02be000405c80e30b6e16e40bc85c70282039c12f86a30056124c99242439c1a0c347154125913624da05cc15f0ef20002018c3bf0c7610dc9f34007a1ee43d436c90f88003056c0a1815f000e00c4000828d024a1e741fa8db51b4e02e412f8e06824b097c10a4001800e000419780d1158606340cd40dba1d60c3c83c4001824a057c0ad80070dae050cb61877304060f5c0298067082204c437d870d0826036c20a8ef71e623cd4121800081b740fc81190412016036c15d8788882b0d2c4439207082a457c8b1860720c51056a4290610486525a209cf23206244e4a4291348823024471b8a27225d04960af815b000e00c407a81432d8605040928331065e1f143b9879d00ce01a40c6821f2caa11e46e281310dfe1bb46f28434824b084c06880910f3a44bc75f8bc9061a29ba018d6eb02bd001eb61815f097600acb758006805705fc0be8ad30821001eb6184bb1c6e44cc2e7815b0286057c003915b14461f0c7d4802a800f5b0c25d91330b9e001c015c125210d001e0af96c3097638dc0ad8f2f02861e746e28ecf040600c481e9133000e00aa208cac301a100ae357859e800f173c2e880a722ce456c443920723da488c8b49087012244bc01583f50616019c869905f0576090c00343f581221fe489743f184be2f1a1f5c071148e1d741868f5901663c22168c2d1114d0f9e3188a08879b0f6421743cb971a00b21d9cea101663d8a1c6cb6905610de61fd863b08690dde0688a9d1d2a367418a855b0cda3a0a133cb2d0d6e2102123c25f033e099c12343618ee2134c3d296d70a710bee3bf84bb0a720fe42ce42d1891214c40928a0e852f0fec0104293886a1dfc5ea423b86161d7a0f5cfa51f3a163477341a3831a01b414b81a300ce1d7c47481af0b6238ec10f87030d3a4a145cf41a3852e085403681dd00ca0f9c0f58f9d0c063e5451f821f0dfe00340ec82e10c3a19bc0d186e712d2237c40f8887111a481c3a094a1293e13cc11d875e83d70a5c10a806d03ba01941f3821f0dfe00340d180b904ae3b8c77288212941068e0c681a3052e063410f8e5d00da48141f3875f11d207ac73486dd001a1c0c73641a38602396c72e8e3f00da0a5c10f821503ba396437f8065001a0f9c12b86030696221c90381a300a61dca145c4bb00d908ce282850f085d03863b9821481bf37c4068407b92d21b8a036c06d1f5a0384092828b1f76244c0c68f9701be3fb40368187110e3eb41198f9f037a06ec03d428b831a01b412882148427063410a40df831a01b407385ef01be5cfc9f8830081bf063403680e71b923fec06f880308d9037e0368fad01c2037c7f041d7861e0342092c36501bf0c3c57380d08187113c0e1407b9fe6399c2548fec80db3bac036807b1f2e030c1038fbb082222843af830b069622343a080df1fe61b747fb830b01c22144b2040df81c2075c9048fd0818701b403d8f971dd63fd4b9487f5111a1d0477580c31cce02cc79d806d00f6087c7fa80e106022ba44ab80df0bfa19e402683410616523cb6a8ff71ff616cc36c93f102523fcc356864f16b5037e180888f10c222343a088872446481c036807b1f2e) (ReplayFast.packedGroup 6 0x1c2421a89f9043d05060ae814302fa000408982b50c0a07c413580d0812701ec000850b00d23e4c0ae81430ab60bf425d82b5012605049108e8c8283050c288850b0a0a050410f87df23fe0d4441c41418a221414a3081cb039e1e9442240938fba2ed203dc0010a1601a47c9815d0286156c33580cb022a0cb40be82fd02264c3c101825f097601ec0fb87dd0e4a20e41df8adf0466034489783eb00265b5c135407b840e0bf442285110a0a466c3cd82a680d3000408981150196142c034817f13f6054434889d1065a5a42034c069006e000403489fb02a215ec049969100f60334085830d021f07c4068410ba4863c8a066cf5d212602d4786407b800201a4282971913f605442bd807b01265a4428589d103e2081c06880cd0dde101421180e18ef60c347ae8f0d01663a62049c02b0a16110402680451dba00dc04980b98172043a049d12f040e1bbc198407b800200ac4fd815102264c3c03d86910af6004c9b2904f0e0e12c4b6b8edc80f700044fd815102264c3c0268307019a12c4b6b825f1db901a600085110a1e142c282806902ba024c0a080e1009a167422389d100f607e434684b101c703d41f4407b80021414288806902ba059404980e10a16143c0a0804d0b3a5a441e28113261e034c00680e308d20ad441d81f101a209ac03d96d7084e095c12c83cd12a60afc49b40e380021414288806902ba059404980e10a16143c0a0804d0b3a2744b48866b043e03342fb840508420a8c14c864110890386034815d012605040b2857b0002044c08a85110a1e142c282930f01a6038400989d12d224d9482787df0e06003441c840504162edc40087bf01a2113c26586370c3610d40df83610e5e1a4c09280e302b60c34085412584ae0964092811a82b729544618aa48217406c46190a881c7405c461908e81c301a40ae8093028215ec000850b0882012c10a821f225e2edc0854093800201a40ae81650af61444287850b01f21414987809301c2081c8fd83632d220cbc41c80d101c615640ad818b08d207861358a9d0eba0646187891c831711c420283ac82b709440698071008a07442ce8e610eb207a40c585232d5645ba071c32f01a20d8c41c850b08d611b41ee8ca30b8611041df804507e903862bd80010a1603843779365066244bc073817900961102070c06902ba059404980cd080a003400082510af6113c08a85110a1e03e4282930f01a60f14026842308c20f641ed84210e2e0634073817d0cd611040f880d10f6e0d5440088390c360c140cc86410e5e0384071815b0b360c340c88bd30ace1adc15f856318c506461588f0b01663d6a0adc00d071a00344b28bd30ace158c4be40e38676038c4be88c516d1038e1c38631139a0eba070c0d1001a03840718369075e226c08d40e394ce259454440e1801a038415f8b13160e254c59f836d0152093a070c7ab17a624dc1b68a88819b15ec00085110a1e142c28284730e9e01344e883310b3a44bc0bc80e6812715ec00085110a1e142c282870f0e0a07e423989d106620134897859d02f21fc2034c00102a227ea000c069000207440af80690002072c02f80e080f7424418690aa80030004049807a8003057c034805f261e0114b6b815b0002050cb61864d0c9e191c0ea81cf0c7620e40a08215043e0d8c1c480910cc6089c5d3409382be01a402f81b50376038203dc18d02be01a402f930f008a5b5c0ad8071000203d40a1809f2d86034c0ed825104be033403d841d017e21bc4b48191099e5bac246855b063e0ec43ef80e680f7034c98796c302be027c07a806900e2076c128825f019a01ec1e280e3012503360f48db70315024e0ad8069008a057c3ce80e700be00040a1802d0126413c45c905901a22e942ad87ff0fbe1efcaac8c0880f7057c0ad8143000201a498781db04be094407a96c301a603340f481e101c6003402f80452dae01c404f879d0b6e00b407380930cde02fc437807b001a099c45c905901a22e94318855b224e1ffc20c84250d850786069930f2d8603d40f4815f00d2017c02296d700e200040ad8143013e07820f4ce6113925a8c4e240cd82be056c0a1800100d2011402f930f03b6097c12896d700e25b0c04f80d31b6e062c06681e1817e21bc4b480e303231074006805f0f3a16dc01680e70976024c33783630dc620e418f86af0aae1d1a066c0d32d8601a4038815f008a076c128809f00be36dc0c580cd01c61e74016808520fe449c8768aa120b644f41878601046a0adc0f440cd84a2057c0348071013e36dc06996c302b601a403882510316057c0a18001008a017c98796d70846097c20c80f5019a5bac058879d0126039c350831f11722e9406840cd808a03342db418b95a65af454f80d114a20b8c1b3882c819b108c20c84cf019a062c07382190d42119418f418b87620cc40c54069800203d40ad814302be0f5c0f0870b00d206343b9806703220a0c0ef419193e60f5c0f0815f02b6050c07a800100d202448978fa90a1221c2034c70b0e0a1c3c07887f1078605e414680d107ea06442fb81f908ea111c1f4860500d20084281887087eb122429888a7061e0c349e8906c83c30f5c00083f508261fc410e82990dd61bf44cd81e088270fd4078815f01c6056c0a085b707ae00040a180910ee6019c20986eb0dfa120418386632b12))))) (q (q (q (ReplayFast.packedGroup 6 0x236387800c8113286c02d8ea5018622343a0804f1cfe05041018e7106821f443e5888f10c2390401d82511b2a366404e808d0112573c48b40c5839e3a9a00cc0c3111e21844439223009e39fc0a082031ce2390401d817d02b6365c06285f3009a138450181f70522113c749809d010a002c0ae830b03e609a438e8763003214e423d83fb0b3905760278e7f028239041018e710076030c4478861018a07dc227809d010e3934042815b09c222444aa805b02ba3a92062c0d3018622444aa888f119e21844468741110e488c0278e7f0282080c7388e410076016c752815b0e5e286c6ca8d991d3e27944698225013a1344042800b011a02240438e4d05223a4c062830b02bb523c1008ea72b060eac75587931d45031613483410e421f4444e974a8187013c73f8141040639c4720803b00b647a4752404f80b6079402780e680cb1e4c725404f80b6013c74f89e500c9013e061805b1d4a286c72085f50cae013c0fb8e5523c607e2061c28f089e019474f804f00b63a9450d8e410bea195c113406580b63a9450d8e41011600f48e6885d23da0a3c0e5970080b70504107814100b6081c73f405b9ce217b40ad8a1b1c8200ec04580651d260c5402d80c51caa030c0ae8221089e1a8c0fb86531d3e2f640f7415d90be21748eb91ed10ea459a061c233028101960a08e710bda056c0ae8065018608ce3828eaa818739c475185d91c82030c351415d9436390404586530cba3a9c0ae8e7904663a8c104888723da07bc8b4830b09ba3a72119c1bd0281057632e8ea71c82022c16488468057079450d802b1d3901960a087011ce2390404581e50bda056c032882b0d463a9c307844f1cf2088443c884682b705743e4814114363a940ad82030bea390473f808b0cae177474f804f051e089e1518e9323c639520adc15b01cd07a642b80d083230644006415b9d4a3aac0a0815b03231c3c750415b9b2e1f743f491c102b63a8c00686d91d4e3a84334820103be3e44985415b8282365c0f48eab0e161e4c3f387dd0fd23a940c88e710bbe3a841138e9f02b6221c44891ed12aa08cc0e789e51d4e19544c442339d420504755870b0322365c10d84bb00ca564c08342278bd21084073877f28b6280c8e084610b760a944578200832307240a0415b830e39c20a0ce8904ba056c7538ea103223a9436d8141001906467508eab0322097475086ff1d56089c3f38bbe844f09740ad8ea10dfe3aac2f38d971cc2089c41c868306c61f7c1ad877f103210a420d851302a62832113ce8904ba3a847558d971c82283405a8e4d02a20aea0f4c1e91d4107e61478e9283d30644755406580ca3a820ebc8091d55073e738815b0dea18248d381cf1c9a124c75041cf82b6390401d8ea50bbe459c44788610dea182404f80870766027422789e5263e10842f582a1009a1dfca2d85c90ad614bc3a491f280cb01947268e7102b639fc0de82371cf101960ad86090926019417880e683970c5474941918b2a397a0adce891c82056c10e8ea10c121bcc23f80b51c99056e0c8815b1c99064674480b51c8105763f38eaa82b71ba44848ea082831c2475541079c9a39fc0558ea680570ccc0eb4001803a0344015817d0002044c0f88690819b024c00e80cb8c7a0342049c02b0002044c3b9401d8056000408987730616024c015801d0002143c08380cd0196056a066c21f051a0332065d30f0002142c089802b061605740a1810701260454065814122fe3734009832d04060384b6b84230322072c1868f23206244dc34d912883972a14556883d11850646786902321ae1a6c86840e181c200da0a0c30b003a0004287850b02ba050c0a0802a82b719b424d410782ba050c015801d0002143c28581070283464489741078002142c015815d028620046e640938002007401586632daa05740a18092819b14f4066830d0215024e33196d5022a032c288850f0a16141433692c9040e0cb44e780928057041c01580d0820f0074000811315a6041a015c00101e20074a3a844102f2039c0b685cb02fe00ac0a081d303aa0a9c5ca87e705d5050600080f1003a51d4220802b01ea05e407387f102da171c2dc817f003a51d400085110a16050435193f10afa1f7c3f3855b1032398422681d107e905062bd844313f605444e7402b803a0004089802b020f51d4348401d8262007408380e709021fc401583a0820f041c0ae801d028204c400085110a1e142c282817900960bfc2ac851110e1041e0a0801d000214440a88afb10e1007617e813100d2000408a84bb003a05443fa8afb15c203440c680e72b1655cc0cf945707ba2b0a00ec14100d20bf425d81310002044c287850b0a0a4c3c0ae8143020e01140ea81c72dae0074073842f0bde47fa083c15d028601a417e84bb0262041c078814100d20bf425d813100021444287850b0a0a0bfc0bc802b01ce03d41af41078eba2a742ac810706ee06440684141842604c6000811311820bf40348f930002045406585110a1e142c282815d0286156c196807b0126097c0be84bb0b9e44cc79790d31f020c3405980d11d9e01140f8859c812705f429e8edd019a042c022830d021e167203dc09300f600040348113261e04c402296d70c9a05041198391043e03d410c41418e0608b2098c09300f6000403482fd0a1e14140a081310e06) (q (ReplayFast.packedGroup 6 0x5e6073802502f1024e049815513f505e62fc86870642133412340b180fe0142012c141096200342518069089e007c0bf85c102f600940bc817d02da039c06e819703a239844b9819f01621cbc06981fd01a2093c12f88c304ce1adc56c889b15b9099e84090cf062a2a6212fc8e70472408418a9012849f289444d8a20832f05e40be8b0102da05fc0a08069089e093c01b819703fa0344571831511864342127c17902f610445b14141876a0502123c35508d5056e0c68303115905062bd8069048e101422184770bf205044fd893b000201140aa96d7003e10040ad42359b6a370c05a8e06838303d421b415b8886363c5d784cd038105064fd8247080a24ec00081550282200c40492b8828324ec000815302aa15ec0348247080a110c23b86870bf20d8c337800d089e00dc295815b1dba11ac107820701da050430e970f046a391474384f51d8908d603b89c913fe1f1407a80308283113c0a082350c4a070c793840d1c89091e12f8069060e24ec4d9821d0cda0e040004235a106278c74341f383e60342119c0a70b8618242e4819f1129089e2a7855508e1089655e82bf157100c6018832083df133416d879b0c6e398419040e3809a038a0ebc57b0d0e45e20d3d65901a1018603096d68323380c6dd80b51b59023e4a1891d032215bc047808b1db506467a580b31de904be7328036805f00bc034818d207a417c1d19150825318cc00640c38e32030a070c9c7029d02e619d881c80d30bf400dc0dd003602e4097401b8172006c21084170846107c00680e10976119c23089fb127601a40aa81531206056c404812903221b646d78dbd016636820c8c26d1b6104a66d28dc1016636ca070c0b90036105c0c684a3025203849f89213034e0c0400980170322124c0cdc1550b3d064607384a113c245fa076cf491cee02cc77940e18252006c21185b907c2038426785b702b50386094801b07c216e42da84230172105c20f818d032203b4981863d01a2066c011827d01c2203c289815303e1066e2ce880f0b3103b60c6801b082e02e409483e1032216e425080e701da19b20c8c493015a16cc778820101cd04a600d84a30172105c20f81290b7217cc1f088450322066c3b8859c8337368c4048001032506462dc84cf0aaa16dc4ba8809094104a600d84170846107c0c693f115ae0c0409b814f0afa20e43b88513022a054ca1a84108173006c20b85ef08d2066c25580b903ae557c0d38ad70602053c2be819107ba055425040b983de2eac00a84692abe006c0cd84ab006e17bc2108417083e06340d38129029e2b5c180857d03222e7cab984a1040e05540a880b90666144c13e85a7059621ca0fcc65d2dd907c67778e6d01663cf20f7c01b0336075e25584690bde107c2bb84c924f247fa0cdc01b084611a425d87070e0610840c68edd137a066a0e7d13522721b6489b41a78aa24fc40a741918bde069a0aecad7029e15f41ee412989924fc409b401b803605740c881cf0aee04a40c6821f23ea17bc4c641cf831a0f8c240821e825306440ae801b031a087c0cd85ef0c561c0c09480492daa3b720e5c577000247d20c8c25f0035057600d818d04be1d4a00dc2fd031a10143bf846908ce1d4c0c680e700361a748fa804d02ba00042218155065613b495c880902b505760f8817d025a5b5c02f839c803706340738251076a27ec0a7804d000205540ae96d7003645fc924415d829e280c0008b0906ca013406983b5001a0f1407a83e90b6a17ac9818c0905c20c144228b110282189c0ae8077105a0d243ea8abc82bb27fc95687ea82b736d46d380b31b8505067988f8301663b42083c43d0f7a1172076c1f10739031631d8296818742e4006408989560032032c7f301a1016e1c080d0809f253c068403986fe0342015c0b31eca05547ea401982aa02cc7b0400b831a050412f8a1b00163aa473885e3001a006475287cd00563a9c32a86d91d463a84720803b22ce22444aa8681089e2794150931f0842013490d877e805700ac0eb8e9c8057002c7548a1b00323a943e68e710cb622343a0834106160c3c73f81cf22fe523c0ef801b01d900660a0820700163aa473885e31c8200ec8b3888723da00640838e7f1d562024400802a8033050475080191d4e124c12340198282081c73f8e410116286c0058ea91ce2178c01d9167110e47b48b488470cb23a7473c81ef00ce0c2c18a8e93059a54ec604400b809e39fc02d81411436080c00c80890616002c4f285f30072019418b8311029e3a4c74e89c70a8a005450340398032022402d8ea5009e39fc0a08e410016115422d83010072080c7388a1b0076177c18983191d3a3a4c2a28e7903be52940624065809e39fc0a0805b1d4a3904005815d040639c450d803b0bbe083422d845504a236546cc854d1222237c49383970032013c73f814102b6016c7528e410016057418082031ce2286c01d85df041a3a8404483691d5624f42ca8c68807305041288a1b1b2a366472680bf02aa219c4788e9c80170224185804f1cfe05041018e7100323954061889112aa223c430888d10ee390401d805b1d4a056c04e800b010e00e472684d1291e3a9c1d582a51d5601947514089809e39fc0a082031ce2286c061888f10c222343a08e410076016c752834102ba0274043808882bb3aac0a086790321) (ReplayFast.packedGroup 6 0x65e012857b032e11c40c0836328e60bf42738bb8832f0bac01f4181807e00340128197008b063407382eb12ad00fe0228025039606044b98e610626280c0fd803e830301140c0824704be063410a81f3044d097e136818d004a1242123c0250bce17ac2394181808a00940c085eb08c5072e2bd81ca844f0d6c15041cb808a072c02284b9021a04a41b1822704f60a3c4b993411cc1089e02284b902520c4c15085090eee0faa0e5c4b90303099c12f824712ee1212096c609004a15ec0eb81cb088607f419540f78a0e10c2022c47b008a081c16e404588f60634022816d0d0e179c31c84b481c705540004045865a15ec23d802501c611c45668443008a081c0de818102fe0554047c02503aa072c0478008808b00940718acd062615ec1138311065a11ec34385e701ee132c2de860b0c1e0764096804500c214140d38165006103de012904f0652119407b852d0d11119612b8259022e0d8c4c18025209e034c4a9869126660ff403e89370862164c6e24329804a113c80e88c32161038e2bd831108f61a1c2f3836308ca038c1ec8e530af618ec194447b86c600943a78473045a0c4c0c680e703aa15ec0a7809305fa11ec5ad8f2f13b23b3a23dc04d03e617ac32783bf08f6280c1f4872d02f2034223ac05505d223b21b1c579004a0d8c0a78475081e15540c680e706720002267c64f07fa10d225bc6d70d79003625b800c84671b5c45f41cb8dae08ca0aec6d702b903460e580d086ef1b5ca0042fb8dae0bea185c30b06ed133636b877e84471b5c1114323801a0c2c19144bb8dae12ea072c30b01c90a2e36b828a847b08f400643dd8dae0f720b5c00d02d60342265c6d728b512e631f800c87e30fc400642938dae0a4a24ac495001912d64ee80d089632d9c06842d581a21b5c16a44ab8dae2eca254c30b0d0a0032253c30b2b1107d618581f4894b5c84068434786160d1c00644a3861627fa24dc6d7173d126636b8844820b1b5c08244918cf600321a6c00d069a0342126c24d001905260a4800c87830f04068448d8dae2c421bec37d01a112164f080d081fb1b5c07e4483913203421cec39d01a1120629f80d082370c2c08d447f861644ba23cc6d713bd051e0a380d0814f1b5c05344778dae328a235c87b001911a631a800c88cf1b3400644638fc20032230c72900190be606886d705f1116e35f80d088ab151c06841fd83fa0342223d24501a1111657680d088831b5c995442fa4320032212c00d06161db20c7c18f0019108e1859676883f16b406843b781a21b5c1db441d9bb6034220dc75101a110662d480d0882f00341858744871f0e3c0684415924a003216cc2d901a107b618581ec88270c2c7d4440d8dae1692203c30b2591101636b847e8803165c06843fb8dee03421fac61700190fae2b980d087c315b400643d781a2152400643cd801a13a406843c39de203421dac9ab01a10ec636b8b5e875b1b5c5ae43ab944e03421d1c4a500190e86438800c87231b5caac438d86165b521c4c0d1133a00321c0c30b291d0dfe36b91fe86f32924068435f89ca03421a9c30b18110cd61858be886671b5c9af4331905e0032197c98701a10cb634e80d086575a940684329880e0342193d2bb00190c7e36b95ac86331b5cac5431395a20342188d1f501a10c3eaf880d0860f0c2c6e642ff8dae555a178c6d70cc10bae185866c85b71b5cab942cb8dae559a164d4bb00190aee36b92f0856f0c2ca2b42b1a4160342151d28b01a10a868fb80d085330c9c068428f86a60342146c6d7261509f6185917e84f71f1406842798f86034213bc62b001909c6411800c84db1c2c006426b8e120032134c6f90019099e37a800c84bf1bc4006424f8dd60032123c6e9001908fe367800c8437192c0064201861608020f7c7110019067e240800c832f1c04006418b8dfa00320c0c33301a105fe19a80d082f709e40684179865203420a0c27b01a104c613880d081e709dc068402990c24e0a00fc01f002e5b5a012c2fd031a03cc014893b004a050425184b10af601a409880e7042a118c4fd800102a605540bc80ed16c6200c29c9351031505e60738463096201a4227841d085a05e42ab831f206a3bcc80a903f0116175c130417988c6085423588cb0a1213340dd8809088903ce014893b028215ec03489fb0002054c0aa817b096200341b184630bf21a1c105820702f220e4404833903de37546eb86dd1ba100a60c0802912760504227800101e6039c461806902fe4524718880d08d505fe0348809100638bc23540f3876a27ec49d800102aa054c0c0813101a600940a0857b02fe118c1038179101203ca0bfc93b000215ec03489b326ca15541c0912e826324ec0a084a30af601a41b186a70262086a014c93b0282128c2bd8069005205fc1b186a7026326cc2aa8339026105fe01486af076a24ec06980250282128c2bd806913f604c40a9815501e6081c0bdc9b3024b0e0433640f3830212c40068069089e087c23185f90d0e05e441c833913560e0c29c8507099207bc0798435037e1904461872f024a38020bccedd0856107411a8902805306040a0844f118600a20bac23f02e900a60a0893b042a024cb4884b101ce1a1c2fc821b0d5e0094034817900520de429c88391d8a3de40598f2680530fec31d81bb00fe01f430d80290059))) (q (ReplayFast.packedGroup 6 0x249c4948933195632ec47e919511be06c466284d9072e13e41e280b7266a12240448cb282ff01ec06982e9111614a417e800106ca05d419d838b1bde32d2090c07b05d20bf4038817f01a604840a5922511b2067c0e0888b196a46940ba41c1833e01ec03882e902fe034c090922511b2052c17e8cc1035b2b6c634419f82fe06561c1800082ff05fc3c08175031a100c0ca82f3032f105c439419580f601c40ca82e917b614a417e8cb50a660e2a0cac9f1098d05fe038817f02ea06040c7c07b05d20bf466080ff098e1dac3f2836710fa1cbc572418185e64c0c3be838326f207d40dd81b5042905fe002807100f60ba429490c50b1224ac490922506e2131c9bf872f02fe152c65d417f800a01ec1748529218a1624495892100e248941b8937f0e5e131c49488fb11021e0423e84d5069205d40bcc005031a100c2a58cab020e32cc11f823d01120fe4193849f0ab2105c03681551375052e002807b218a2202096c1fd07ad04960aa903081bf06c423040bb80f601dc91289ed079259cc090407d8a7201f41fe84cf0036008203dc0bb01be0f7c4db807b0a720434092407b800a01ec06f83df151e02ec2738b1322ea249c47e884117ae4a740698b2d15ae10ba092c2710ee21e7c486874b0eae2b5c1fa82c881770374002807b01be0f7c54785610fd614842c4892b1242058c5468b132666034c05d8a830ed64f04170818d031e21ca05dc00501be0f7c547807b0ac214842c48929232a058c546873927ae22ac15893030f62027c3e98459017601c412640df87be0494096800500f6058c4ed8b79165224f41298369125224cc8ca88df072e0b8406f8b3d0cce2e5c0c684e703562e2c28c853881bf0e0c06f8322825b0014092807b0562058c1c48b7916522cf45cb893d13ea052a092c07b0ac6049449e8929115604b41c48ecd0e5e1052096c07b024a24f4096817580b609e4158816ba86a0506027817b00b6000422382dd03e605ac087827903fa100c3c683cd0832017c1ce412d800a24cc46f8929115601ec2b18ecd070a1cbc5939631234a2c8458b82f3120904960028125163e001403d8b772c3a24cc46f838507360ac45984125800a01ec2b18389082a48e458f407b85fa0f7c545807b06620e241388b230946094c20188f280f701ec092812b800a0e0c58780df80022b5a03dc005024a045406f82fd07be2e3c5b98a8b13922e140b18b910e7204acb18898b132a1df41c1930311fa238404f960306120f1403d8b7d266a4ffc1f686af1f3504ae158812585fa0f7c092812b00b6001417e83df16e615a45c78b370ed6238c06f8a8b15922e1460d872f138249da095c2fd07be2e3c0948577170a176c09541298002053a06fc1290002053c09482fd07be037c2968b850a2a140c5c7855302560bf41ef89c906fa20641d0834682570f7c17e857d17221ce45458b372b86261446f814b164504a61c1805b05fa0f7c5c78b370ed6238c06f852d170a2a2c564812582c62e4206fc2fd07be10dc2bb814f05fa0f7c0e040cd8a7603a443240c7800a315a03dc49501120fe425c8129064e0f8403d4093800a158c2b08ab4811f0cec158407bae220c82026c72f245101161b7833b01bd00fe148817e8063078c0ed80632dad00a622282dd009e174c0ca8141049e0fc41fa4025833e2f1a006c37b0f490016012800503f600340c680e7005209a449d8957024a0332014c00503f600c401281ef031a039c2bd83a7044e24ec4ab807b0aaa0ce2002c005044e00941da8045000a089c047804d10060ed42bd80250052081c0c88406805306340028227006200942278029229e3ca481b908502ea3dea014c215000a089c047804d10060ed42bd8025007e00a4521901120763d1c18a86590bf602cc74a91b50376402201fc0251b5a3be47968edb08da19642fd803f236a06ec77a40298bb20094227803b0412070c44780291e9d023e0188025089e030c0518f2f22a20634103903d05a6421a002c00510120136000893a800b00947978005217e089c0e54005804a00c48a88f2f009a113c0c681bb03a240f482f90f30076176410481c3110e223c84392072446218404e8085000a56ac13e840b21a605e4899404d831a24ec17e803106c60094047804d177214e40418297046501360128031011e122402683d907b615ec049847704660a5c27f8001090a20343eb830701cd024e01282270bfd023e07a8227004a023c02683e90bde19fc053408f8af600fe018802508e62b345de86cb016a02cc18584330012081c0bf4031806200fc0e9822c806300fc1b181fb00621e6c123403183f6179c2bd803f006218240e9816d018e0d540e68215080e04b2018c03f0062074c0b64031853e179c2bd803f004a167c04785590f7e0d543e0880b127627ec306812b08e20bf40a993e709be00c2047c5e70d0e24ba01fc19703aa08840cb857b007e009404792fd040e089cb41880903c1023e2bd808f0126053a047c02503ae00fc0c081970442097c3228793035a2e541df818d037a15ec153872b080e023a12fc363048f0bf45dc4221807e00940c6903d089e075c797803b0696223c4308221013a421c0428200832f065c113c9fb01c624ea0cbc197004a3cbc85f81cb804a2fc20cbc21305fa065c1168181007e0d8c5dc8793004a0acc15a80251401) (q (ReplayFast.packedGroup 6 0x1cbc026916f1256248406e8ad522ee2c1c15881632606060493a80e301bd007e018804d05fa209401482b10302007a014c01f00e2006c397804d00f60bf43f287aa803f09cc02682fd003e009606e8afe803f001402682fd104a2d2c03d811902c62af412687ab11c6006c397807b22ee25ec45b876b298a03fc0d8818d080611840f18199050a0a54161804f061a0b5a00dc04d05fa006c03d8119082a209401288e3003d009622d81810499007e026816305fa006c55e80dd15fe1054412873900f6222c069854b0e9a1eac13280ff273e45dc038807712f606c445b80b68037058c026807b012600a403b801b0aee007c44088b10691007e00d818d05c203d4156401b831a006c0b18029011a01ec03b804d0a46024c2c4892b244a23d400f82e1055a034c09184f1080645ca00fc00500f601dc0268585069203fc5a983c7160d006e0c6808f0052006c044804700f60464201801f05fa087c10a80dd004a064413b818b06b6076c1828141086e129c0098060808f023c03d81190052006c0368403003e015c02f81552dae011c0128277049e26ea047c04d0052006c0368403011242fc0c6915d20be40f42f18185111222a412d822b04520fbc7c0401b800a058c014808d00f6100c044807705fa0134049801b031a11ac0ed82e10b0a0d2407f8b53078e2404583408d821a00a4046808920b2152a046c08f011a09ac452408f80f600a403b804d02c6024c0048a0103660aac1708374811301ec08c8063036a06fc7c796d680af2bec0718ad68053041c02b9303011209a4127821d07020244014408980ae0e0c0008ad725d9015e05d80f9009a21a441a80570242100c0938089011d049e0368f7f02aa44c485e8231045245645e8905c8243058c0268b590e721a5c5834057809a027c02b410781760134083809f260621a402bc0a9163a08fc02b4107820e043614c84250745041e096804d0176058c5ac8869011201b43328f8104ee055402e4089800a058c02680bb16b203e441a807b0f62148c0498589125222ac5a98a3d1472465449388fd0afe0bf4044801b163a240421e93ff266a2c1ca8586bb0d7213dc1f987391f1a4ccc4a6813d027e0c5c1fb8ba0817702ec07cc77104e214e4086879e817701ec291804d02c6024c2c4892b244a03fc0d880bb01a6273409182e100e2100c12e40bb831a01ec291804d02c6024c2c481b101fe249c45b82ad05560b84132858500e202de23082af03320b0c15e876b06ca045ca1a836d04f101762e7838d1cc9015e044819c809b058c06e805700ba013405b8031198d02de002807b016e148c8628589124e23f4026805705fa05246bb8afd2606027c05d81071afe08fc23380f925d9041e981809f27fe4cd435783ed25da11a407cc42506a902ee0028d770efa0a8424186af27fe35fa05bc05d009a015c17e8cc10292363202ec04d00ba02ec03d82fd18d2094c1b5884f016d02ee02e807b01fe0b8c7dc80b78a7206aa02ec00500f6013402b811905fa36342ed90c50b1224cc46f8adb18dd0136002805700f6046417e895100ba00c42ed80b705fa319c03d80ff05c6094c1b58adb109e1ee446a88d9036201c445b922527b211840698199057a0994027804d0e9902de02e807b01fe0b8c1579715110a3ee403882790362118402d943480bb0174018c1ab0a720c1410d807b0232100c0c697510062087c10a834d0026129a02ec05d00ae01ec17e8cbf2d4224cc46f808f070a3072047c27900b605aa02ec08f0292015c17e805d016e100c63382b107062c3205bc2fd23790176002814905e60bf403d81190bb6254402b96a11252465402e825104a6063462a8c61078214641a28425036221cc0ed82cd00010176002895100f60bf408c81490bb64d841b2807b05e60bf408c81490bb60454000813901de079c098405780ae017403d96a11266237c05b838502e902de02b817f00ba01ecb5089291156046417e81752c62046a02ec12100ae01740ba876b00f603fc174833b24ee0d9c42a88d5036222dca05846080bb015c0bf807b05d20bf465a8175067658c44cb88df075e0e4a02bc005024205fc03d8529031e43142c4805702d232ac02e8367031a100c0934057831e02ec3c080b708fa048407c8057047e08f404483f9064e06742ac806d02aa26ec40c84b90a06008205dc00500f614a48628589125624840bf82e901764dfc7dc40f9800a01ec294818f218a16244959225124224a447d817f0f0202dc23e82e901f2052c263837119764dfc0ba872f09aa05e207cc00500f614a486285891266237c0bf80f919762b6c63140f9800a01ec29490c50b1224ac912892911f6249c47e80b7024206c40c6840308c2041c10a81950e5e13543a694c10a8a03e427c9286832b10f403d85290b1224ac490892911f6249c47e82e91dc21e1c27784f712464cd4059845e80af001403d8529218a16244959225124224a48ca89270afe05fc6bc8cb309863e34a1f8d93073e015c263418f82fe02dc090807b05d20bf466080ff0ed605d40c7836700ee100c0c681b103ba066416288b711aa06b20bfc0b702421e0406fc40305e6267a05bc195000a034c090807b0a521e0408c82fd02fe00041b280b71aea36146608bc527b2066443f9195128a037a05bc00500f60ba40908529218a22042c48be100ee) (ReplayFast.packedGroup 6 0x2e6c064419f93961dac172822903c6212c41f888f10b201e418c8b7d07f2067c57b85130a2a14b421591bb251a2e142ea873303ce08240c6932303f639d205ec1e3017a02a45be83f915ee1284289843b0a2a14b48dd8b850e5e1594af787fa8233295c2be8af302320bdc5c7411994ae046456d88d9244a2ec406993d90a2a49e42ed42bf8afa2bac256866f0d5e04820cfc19d0d521abc404840f0cde0482079c05314ae319c02981ab14ae1edc1b3803105ca098c0638e631645031e3b588d9124208a446a88b702e6489446b919511f615f407f85291f5e12fc391917705823eac03a81e703de1c7c42683bd087d014e018805306ca0d9c000830e80a724f449988df1252465449388fd0ac2160c15781e305720d1c1cb82e10afa398c4e989d713aa097c0c685db17120d1406384230f6e156c59382eb06fe2e04225843b127a24b44b1892911f624ac2b082af03c609d430280e701a60adc029866f11360afc064871d0126048422f85d507a2085c0fd80992645037e00e814e818f1eec4ea80f3164e0dfc5c082dd00b616dc0878598806300c40cf80df018e06ac1b380e5068e398c0cb41ab80b6015a063c1ab018e0d1a06fc19f0062078c97c8ca701be0ae4063c36b018d067e17e8031033e0bc497c81b285e315f40a481e306ee06d40f0836b0111078629480ff0ed60b943fe8396806300c40f082f106420bd47c481b485eb15f417a83778a6e0bda190c1630a6e063a178c1e100620bc4731818e85ef0584204828a85e307842c1826f856208163db857d13860454169930307060bc41c080051749078601881e114ba037a03dc10d053100c6018807b06ee0e2c1c683f925f207840cf84e7064205a417b852304de24a48ca87750a720454289818d040a16841a24377916601ea00dc4b7003508ce119801a8147028c00d4007800e006a05cc0b90035073e0e7801a82bb057400d4005800a0ddc00d43918dc2006a17dc01b000a0bea1c6c005099a006a111c01b000a088a1c5c01b000a12ea1c4c3e700350b7e16f801a86ff2be400d40e581ca006a145c01b000a0a2a1bec00507c90dee00285c486eb00141f1437187ba006a149c0050526006a16ac2d500350dbe002950e86c7006c00284aa86bb1eb400d4359979e006a1a6c01b000a126a1a4c49900350416002810500350d1e92e801a84ab095400d4337ab32006a199c48d003503f600d800501f90cc600d800508f1029e053801a865b1b7c00d432b800a508a194d70d00350be617c801a864f0cdc00d426384c6006a06cc0d900350c8e220801a86430014862431f876e006a18cce7300350c5e1ae801a86231cc400d411d823a006a185c48700350c260028862860f0014206801a85ff101400d42f1800a288a16dc3b100350b5e413801a85a70eb400d42cd989e006a165c00507550b2650c801a8433001410c42c38d1e006a15ec01b000a0e4215dca6500350ad600d800506fd0ab6002896a854f282400d429fac6a006a14ac8f700350a46002833300350a3e0028f92851b0014226427b89e6006a13bc785003509ceb2b801a84e3564400d426d8036001418f426b8036001418c426994f6006a133c01b000a0bfa12fc0051f410976178801a84b7001416d801a84b30014165801a84af55dc00d425397ba006a127c9610035093699e801a848f006c00282ba847f53c400d423da9ce006a118c00528c508ae00d8005292908a6920801a844f4bbc00d4221a59e006a10ed313003507de00281f684370a3400d42178d6a006a0fdc6b3003507be311801a83cf187c00d41e384b2006a0f0c0051955077633b801a83b71b6400d41d78cea006a0e6c6790035072e338801a838700143d4801a8383001490941b5800a2dca0d9c0051ae506c60028b56835700146bb419f800a35d20b4c00502d1065e0028b76832b00144df4191800a29120c7c0051661062e0028ca882ff00145aa4179800a2d4a0bac005152d05ae0028a9282c70014652414b800a2d2a0a4c005159d05060028a94827300145b7412d800a359a093c00519410486371801a8223189c00d410d9772006a083c005156903e60028a8e81bf00145bc40bb8d6e006a05bc6e50035025e12b801a81271b9c00d408f800a3052046c005163d02260028c50810700144ac407b85fa00c403d8005003612ec1d68493260500c60028031009a01ec1c1800101062ec46bb4083800a006c9818383075a0ba429480831aea2ee410b829907023992041c01b000a0eb41c181150afa1edc51182f31c2101ee002801b1956329465482e9189e017e1b2805780022ec2026c16500d9011e0028c548063006c018853900ee14d412c92f9000a32ac1ac8d748063001400d806d04b24be4655930323a6027c0718d751b6e01c403b8ad7018a193c04192ed031a08ca014c07100ee025a00fc52d2991006e018801b0e5e00a400f8047181a13440b181112b0645d44958921125222ac2af81b100ae01340c684032af60a14027801b0e5e1ec44ad84a8809b006c397804d00f62adc8bb8b5880af01ec00f802922ea24a48ca855f0a460fec00f801b0e5e00a417981631136034c268818d084a21ca023c00502c601ec00f802922ea24ac4908929232a006c397889b01a6157c2688523009a2d548bb8b5305e6100c0c6819707f500a603d801f0036)))) (q (q (ReplayFast.packedGroup 6 0xd041ea820701b61594788907906ca114c18e831b10a60e5a003c025012a1f240868007142a0cec7eb81cd21ee078c84e820f034e22b40a182ca800f001c01c807b07be2e3a03dc095000e1f2408682e3197e149403d4039812a0ba43e4810d004a001c2b480ef01b2238c07685cf15760cec01c40ed83c61f240768259170a2c8c22d8739245103660b0806d071a0362077c007012a1f2408681cd017200448008387226e058401cc03911c503b607a801e812b0374003882515fe0a7c01280cd000e209457f851b0e721f240868025039a03bc04a825911c64014076854b0f625bca077ca8b0a361ce40e690f70022455c4718069228e06341e883cf2082459c4468741067a1ec43b0811f03023b4a06cc0e9021214ec09a40958f9204348798069012a20943e4810d15fe096439c90fa812b15dc04a80c280f71f2403d4007804a1f24086800701de03cc290810b03c6040406c410b87860c7c06584810532016c16e86d305fe417c62c886881e715a40779447125222ac00381cd0f6208f43e98739033d03be00387c9021a24f4494892d1156258c077823d022d03be0e6811703c6042a003c007012e1f2408681cd127a24b44b181210d5e07ec10b80ef05860f0a077c1cd127a24b44b181210d5e024c4959225125222ac01287c9021a15a45538aab07865d4c3d888350fa6175406e8ad506ba16bc4a083df0fd603fc317822f2469001e0e68569288e24b44b180250f92043404b824d062209cc3578007078503b609883790546038c07740078c3a15a4a238929115607343d887d30e5e1ce43c1800704ae43cc1078069118e563c877402f8a0614340108069052500963e480ed028e1f24017802d01e600920a3c7c9005e00b40a381a50e72045a0d2c7c9005e067e06e8952828f1ec42b481cd0fa626548ea8937288645d4a23851518362b52012c7b101ba0b841798303031a176c0cf8147064e0094412419f95fe2b545838b13127a302c3b5836d01fe249c06988b724c60aaa0a3c1cd0e721cf439a8825154e2aac41a87eb01b20ca407f81fb042e3ee49d9402f85c2095401740ed81e6073408680dd0ad20b840a3802f033e06942c58933125a237c4b1839701da04820d2c1a90e720ac4252804f065e32d40d28b8483530ac4252804f065e32fc5c781a584ca1d9434a419f805a067a0a3c0f3005a073408680dd028e209457f8739033f4594864818384da0b720a3c0f3039a043449e892d12c6042e09081018d5e0f0a079c10d01ba0b84080830301e504060f180970ad2045c49b89530e724f543b2832e81e7078c04b80f2804b00942b481cd05c21ce43e9899112420bcc3d5851b259503ce49b87b10ad20734016893d125224ac45588f5244a1f4c08b88410e72254c60d85772a9e14b2017c56905c200bc16181e30b1624cc49688df12c60e5c12680ed86ca1abc17c402f83c603b415882791832051c0b0805b16460be420e86af049a259c0c183c9060a0b740f98b2304f2016ca1a8c1903fa04346338813063e107c06584c70a06143432385b700e200bc14940ed83c60b8419d952d0479030e96091dd071a14b204ec143056902160fd85ae80cb03fc4e6405185060192016c02d03a60a6c1b1402d805a15c414e814e805b0c1439782e1021a0a7414d828505e60c0c1b180dd04a207440dc958304b211f4997833301ce053c2ae80c307160e3403483f900a2150414985b70a0a220c0af894b01da00b41b283250bbe0214087888f10c2233c04e81cd041a0e5c46c88dd124247542c58cc11b1a45dc251409d87a6027479340c3848617cc0e080130402013a05acf81207a421c11b905e803f0e34034801e812b17b412c84c90569024681f904303b64102033c38d01e501662f681c28077081c30e80c300d242d4105901f0bb2431c2fd8f05007623cc703805900ce41341048887111a223c44892070e82233c48f94991eae0c2415981e906c643241a0809105fa0e32048c3d50e7218ba02cc20711e6082c80f861d0186381c05a8013012202547ab96ff1dba016425085010a1a0fe41c6853700c102d6103861d0186129c05a8309054502d61058207094e381c0f4836308b5019e30e82070186381c05a830900ce0acc0d781e904d502d630e820701863d5cb7f8edd016a0164891954a80b3088c02c838a816b081c782803b1dba552c13587c90215016605a82070202413402c8f05218e00ec1228bac8203163c05a809f0416081c11a8edd1e0a431c01d85fb02020d8c3f187c92382042e2ec9453033d04062ec861d1f860694448891f037e378c31740b580d202d40f38101040e027c76e81a920990406043803b0d5e027c03485d902e2081c337860100b2459c5d68887111e224412080a9240e247c98896ff046a42d47048e050242042c1dc896310960404114858f071a18bc1dd958f0ed6146c27e4229901a1aac8e0828c83cf01a405a82071e0902d604f80b50a563c9c0c38887240e0bbc77b81a98c2a4c0caa5419f894e0d020b9c55503520caa08cd0bf207a3b3c0de88d120bd040e84c878b149903ce1c5806907f2296a063c3f9071502f60d58e6301e615f41b380530062078c3db8a5702320b943b5826311aa235c46c88db018e22dc47d892110d6258c0b981030452272406f82bf100e20243fa815502a602f404c809b033e) (q (ReplayFast.packedGroup 6 0x4a2005c083010e0d242be826f011200542b094471252465447d857d01161a0c275835b0cde020c0438869012e015c13987f500b620240aa815307f206748c88af702ee12842898069087614b4215845f160e026c0a780d30d2206349f28883042a0cb40dc800a811300542b08088811700541088a9f14761a7c2b0876b136e0b9c5f093d501a61cbc25e4087802a1edc2be82cb15d646dc167872f010e2a7c51d85610ed64f5434f82e7136d021e34184eb0f6e46dc25686d3034220ac2ad840709162b0a041c2fd002a021c04581611516020c3d58007157a2c6c412893706b209a405493ff0cde23fc57593b10691022e00a8007010e1fd455e40878716021c0364033802a24f44959225124215840038a8d16b2043455b872317c2131c2e781ef006608340c6903c810f0054043893d124e23f41bf81610ac2020c00388691306210408b857d01132e6c5f04087802a001c5628e63002a001c5628083163a2d0402b83650ac2511c4958921124e22dc3b58b2d01fe0b9c8bb82c105023312041c015000e020c0118ac481070054003808304de2af2041c015087a24f449388fd04de04341c1930305a60b641c58381025d01ee1c680c680cb14ec0408020808f01b41c68b7f07150116767837b22850086010806908690106069872f161500c644788cd064a0d0c521401f802a001c55b401d871a01b200ac015003a041c52b801d002a041c00f80238706015a00fc01d02f2007400f80f9029645bc4959225002a041c2be92f902fe2e6c7d7401f803a00547318106803b0054018401985d2575a00ac0410046007400f80150f9205840f18019036a05240b182e301120dac13d805b05ba0be442788d503ca228c0f08317036604b429c84b0803300540f18041004600743e485630b1624cc496886f12c6011c0c8818d011e09e402d804f05f250d4000817b0d5e02dc30e8019060a064c0ef839900e20c640934019803a00540118041008e158c2c5805b01a205a4022892b12421f24086801903160cbc3b293c0808f011400a85630b1624cc46f892b244a24840f18041003a1b2415c888507922b6c069836500e2034456b8169031a50d498c8411008d011600a85630b16249c451801f02c20104011801d0f92063c0ca808d07360dac02d804f05ba0be40cb800102f607940c98317073204e2020c01d056100ae10f834d04d6179cabd402382ca007a00ec01f02ca005419d87c9066622cc00e8089003a007c011802b002a0cec1c2836911b24894020816307920b8c29c8305142e29e451b815307160fe4a7440418ee204541c1930314e629fc1c5838d0a72477a00ec023002a00ac19d87b10ac6148c07282c905120d941b4872f003a152c047402b802a0cec00f8165036a158c16483690119008e0b0801f85fa00540a685510a9e01b41c5838d07f21f24022810d0a7253a418080011012055c250401985d20b8c0c5401585fa007c27381690296158c0158ca701f245d4494919500461cbc9f280d3002a05e43ba80d50a2e135c0208757126621bc3c0816b02ea1f2412380190106047c1768097018202fc45e8087014a0dca015c14b003e139c0b4917512524654011872f27ca034c18281410f1e00ac0bc82b10b9a0e0c9818115075207d4262402b8296007c273816922ea24a48ca80230e5e4f940698ca7002a03e2011c14b003e139c0b491751252465428b85631616034c01584da802b007c585814b2ade007c00a8193071a24cc43781410e96020c185823f0362027c1cc8275093900560a0814b003e148cab785390c9e0c1419f872f01061dc4494919509ce05a42b184d7078a24b44b1893310de249c45182af031a01f41a28063066a0db42118023002a0b5c17d84510361018e0c6864f060a14e43b887a704f2016c2239435083201fc3cb40398d5e0a82015c14b003e1dc4273816922ea24ac912872f01a603a407c802b007214e48ed87a502f20b84032403981f2034c1c6923500da03fc071930302f100ae07480f909ce05a48ba892b244a23d430e898f0c9d007e0a5856302fe511c49588f5124224a445587c9021a007c07c802b02d24ccc39c93a70f46034c138817905e60a643d887d3031a05bc461866f043e40f404882ad260500ae0bf8577023a14b4ac2812b02f1007e07580e90f92043400f815b0031007e0a5856302fe511c49491950a4205a439c84d7078a03a449587c9021a0b840668227071a05bc5b24019803205fc182814b003205fc273816922ea24a48ca85170ac6285487b90f303ae1f341c684d72e66063481340198296158c3e49447125600640b4857701ea08842968c1b005a007c87940198ac6511c495892112524654290816b26661ce49e0821d09ae1e1c3b587670ed201040f7817927120bcc0e590f68017002c3f38e6110121f24031808b076600ac059838d003217847a1826108ae00e2031d07320ea3d3483b900d0bca0e2ca5280b32a26411c00580630c0900e61288187111a483c44391ed0bca04343f3825f055203a401c820500020d4c1b288090e3a1cfc3a184c300f62a1c0558a2c80f71794021857d041a0c7418d80bd072e0b3459b88d5097e24440598db88073038c3fa4025804a43cc0349514804b001c0c690271c2a386450a90f300d20e348778043030e1794106888d111e078c3a088cf213a) (ReplayFast.packedGroup 6 0x361a00fc0070016005400b806d0f7602f41be80271576450c0aa83c72606007a013c0070016005c03680bd0f7615f40c6802701c6053a013c01500160df421b9303003e0f1c81990ed15423ddc7168387224e054c403833900d641fc11b905a803f002c65c8a4b166a2b2c1b28294802f4be40058015000e01b400b8abb08de43cc0aa837522860f1c5c5930313d5005e0c6806d002e0df400f800112e62c2c0c982a515961e4c39380af0b6e0e64b6b844706e2104c168401f8ee201b41b2815510120d5c24f850107fe01845ca8bc0802f063400b80f10d162b5c13a8193054a1c9c1cc837102aa1272008c00b00da078c70190bf0022040c0a98155003e4be41988809093e12741ff8551031a1a945e0401f821a10dc40387bb260601840c6806b03b1004600380150016078c85f82e1060a0bcc08680bd0f760df485883c7197232d402f82cc801f078c005400d80f60e34032400785fa00540058007039a078c006833b047a264c4cb896311be04841ca86af06ca1d1c2a980de801b00543e4800d04b609ac0038771054209e402d82dd0802197420d82bd003e09b42f38015000e0c141af8628801b005400580070ee2073400880b904f2016c16e8313083600040078387060a002c00a81e3000e073470990f1001a426a007c00b002a078c00381cd1c5242b4896800d85f6080c1c680690161002e0058ca7001622cc00a802b001600a4182800f0f620734006856104a224f4494892d232a22ac4b187d301261cbc30e833f0a0614bc01386131625009e00a80330056094401481cd001a24f44968963012618740058305001e1ec42b0892911561f4c397833f0a5e14e4280824d0d5e24cc4379195004e01dcb2d803d013e071c981849f0a3200540148033001e2cfc129811a805300540068027006600ac128800b151a260c5578ab322de148c493892b11fa48941bf8ac5005236dc485809f014a028404d930316b2063407f80310246139c42580d51571009e006803300560944005807b071a0e2c01385390c9e01c40dd81d1067e00e45588a8d22de148c6db877126f224ac04f8b59244a03fc09183510e96034c13a8bae80730054005802b071a193c01381d10a720cfc397800d0ac2003c0e687b100721f4a01ec02b0082003a006c015126e00cc55e825316360734005877115162a7c015800f007a00a400680419d923a5424b826d062a3a0a006c015153e00cc55e800b0ee224dc1298b1b007a01b4015830503aa0104006815501c605742d54041802a00ac0058abd060a003c3d88569039a0944357812112be22ac3e9872f16161e8401fc8090001003600a82531636002c3b88a9f093a127c224850107fe003201ec0150056002c182800f0f6215a40e6825100f60e3401385390c9e01c403f87a50e5e1f4c4ca899310da258c05f824d013e1abc57b919105f500e668e89948057002c97c800b060a0634007802b04764c0a013c38d0c9e019a00fc5f104cd003e007800b11660b540198305031a00aa007c03303060054019800f001622cc55e81cd00220cf446491d705aa1dc40fe818d01ce043c0f9801f071a14e4327807d071e1a44031401f9e560d2c81c400f8562022400f8033001e009c14880fd00161dc401c826b0b06153c0a1803d040e014419f8505008d00f600583052af500e613c805903e600fa019d2f90015007e00592f9001e002c3b8801f001e002c0c981c2804f003c0058771003f1974150400f8066003c00581a7003e260c04b8027002a160c1c68279127a24cc437864f00fa019c038807f017e016c027809f02be033c20c4027802a24f449388fd13060dfc5628ab90016009c1e385390c9e114200fc01500161dc449e892d12c6063410f8251003d00ce00a800b001e1dc449e892d12c60f140c6821f04a2069c00f80278b06002c55c82250082009a00fc0390499003e22a800b802a020c17e800b003e20945538aab155215f42b0826f0f6e102441a81170fd603fc04b852322de015c494892b125a016c47d922512c61fd415f815510122bdc2ad843b0066462c33780930242117422f85d7042e026c04c814f01a6032491a81230c5e01cc00740338106002c17e801f0afa2aa44128117012e10243f5916f125a258c01e82be80170bf400a80070106002c55e810d00ba01bc25283c305ba032c36982ff006501be00a800700162af4041810d00ba2d64037813b002a002c00380831306043402e8b5906da2af4037876b0ac2511c49388b711ca2a3407f85bf17c1017614c975307064c0c368849300b901be00a802d0e5e1584a23892b12421dac8bb8277019a2a32005c0830afa021c005803d829e000440487e70afa1fd40aa8af706722e62005c015010615f4045826f0812021c1a4866f09d61a0c1ad808900162a2c4208a830ac2511c04b836d125624b44b181210d5e0b6c3fa814f01a6032400a80d315161584337809704e60fe4a23892d12c604843578da303f60c440f78391125223ec49388b70ed626d44dc80e302a612840ce843b02e6117422f852d007a0264589889b0e660cb4763400b8afa020c04383490112022c34184eb06b619bc13784090a52002c49b87ab11c6025c3b580ff049e04441fc836d1762034c00088091b461fd407181531f5e12840ce887d02e610ac45b82c5033201bc348408980b6))) (q (q (ReplayFast.packedGroup 6 0x40f42e7905f01ce3cbc0309167110e22349038741008e009c053827d00260702013d15b014652641b78be71f01006e00c8001071600140c68e37040e09742f7822b0386197c40882b51292271c10c8be7005e06f405a401980020e2c002818d207a173c71c8e3504a2450c2f28043003619bc1038f2f210e018c02d805d004e227c4648029110e481c023831d06360084488905f12ba06ec00c4029a2ce40f2013c0010716063481e81672285008618e831b1222061c4ae88872786048200dc0010716025a00cc251091218740de80b71d1e417a008c0e70466006c14b400d80020a2a002c22d0002003c1c58f0300c2084c85f810d0a721e04331820b052201640e1901d216e0cfc2f781ff091222440df891f0872412a000c009069e003c00283f9003219bc006810d00421dc415e85390f4a00040ae82e1029e0044357855d260604844b3896923aa237c2c58025003e009c01f401980320034010c009069e0fe408688090ee214e401084a115ee2ba40a994e8804300240aa815711d6477a00cc3f900020064008800c8033000456b800507f2057c8be85050226008400c807f083100661fc815f022a000413a84a122fa00241a780192e6e1c9c0068b0b16c1006600283f902be14140108115000209d4250930f001201a4007834f001a2d840168029003242b47808065215100660e38bc2801700640054007800e02f40054053800e014c00540c18712002a00ac2df002902fe1bf80148173039400540b3a4c2002a058c2b9001502be1e4800a815b23bc00a40ab8a320052050cf8d0029026e318800a81330b2400540979346005204ac00b05760052048c2a70015023eb258014811b0a54005408b996e002a044c43f0029021e13480148107303400a4071aa160052037cbd7002901ae55d800a80cf0f4400a406588b20052031c0990029018604d801480bf117c00a405d88a6005202dc457002901462b28014809f158400a404d85d2002a025c2e30015011e0038340808b001c39f4041800e32ca01fc007198100f60ee80148077001c6be4039800e35e201bc007171500ce0038b828063001c594402b800e2e42014c3690015009e1b5800a804b0e5c005401f800e31a200bc007183d00360048005069e00340058015001201a40f18017095e19bc00290c106620fe47e2801f020a009c01d401f8b6619740cd81f8802f00540058007001201a400281e3069e0fe40328017228a3cc422c80290125005e012800b0012007c1fc800500ca0d3c02e802b00ce0084017832f006600b4245849306d21dec4068a1d0286225410181ed002e077a015c00b002a00240348591107a007c1fc800500ca10ac0e881c72a2a039c1c3802b004e00c47918459225100c60048153101e123a015cda30786073c10081552dd900960058009003e0fe40028065069e19bc1078207004e00ac2fd805d05ba00b41b48031006600bc0dd8025024a08e2019c811102e05546c74025800e002c2ec836903a20614448891f0c5e00946608b3d05d20b32012c00b002a0b9401240318a720c1a016c007001631a459480e5183d00ae00a8007001600241a781e3024200a64b3896923aa237c49e8b9118d22a6c02e8cc0804f0054003800b00120d3c0f186af09260484981896712d2475446f893d198206b45c8401f802a002400280691dde2ba457d8ff11ffa026c4a483b908b2175c800820f040e3e64a3a8fb302e207fcac788871122247c00f9003092608ac0ac81f10b72282a00fc5fb0cb218bc2d787810e6609648024017802a001c005802d05c2078c1b2839711aa237445b91d5127a2e446c682ab04ca0b1c660814518d10016003800b001210b40138017000a3914214801f00ba072432781d3037a3bcc7888ef708ea1602013c00b00120d3c2168429000a078c1fc8a2f1e0a36ac0d1810d0f3653a477e8153070e3c0200fc0e914510016005800908521084216861d03c60d3c1fc8029003e001405780ad004e19bc015945d0125009e005801502da078c2578027043d00ae0058015000e05b40f182910bce198c1a680271d22431c0db81eb02aa24f40998c68804f04343c8801100960f2a00fc00b002a00a401380090842078c1fc8f5108b2007c7aa4029802a009c0048421085a0fe400b80291ef2116400f894a805300540058009002e0d3c21680370852108430e81e301ba193c0e98a110bb600a4194866f08b254547f8838702aa44a2014c00b000e00545c88d8d05d20092013c0150012108421683f9013e02cc00b84b3003f07e4148401780120d3c327810c8013002c00a8007002e3cbc04d81e3217e173c004801f033a1aa47c0844b01663b3c0ea81c70376454481e81ff111a02d43a0827d0681007e00a800b00da005c797809b03c642fc0aa8abb226607140e881d3037240f4767915120be0154959836b1759005e00483f9002e0674143801101c62ba200bc00907f2005c354803f04e9005e01f801185fa04dc180814f02a215f4086853929d10026004816100d9002602680dd000e002c0f18011002e0b840e981d1060a0bcc00f857d0f7602f41be88a7004e01dc25f80091d2a0e5c186804e804f005459d8b35022256c200fc007021a0cdc5bd8ece802f002c00a806d002e007c0868abb06ca05547c08027078e01140598f2e804f001c0058b8b052a) (ReplayFast.packedGroup 5 0x1c5278a5314a215f400787b7009a023404888d711b623ec8ca89630fea0afc25f8c1902aa20240398075001a1cbc3fd866f010e0e440908093195a07ec2ea800907f21284034843b018632d402887330112017c48d84d500c6212c07d800a801b0004002804d0afa024446c922512422e6c04540078002000c00340058002295c0018001000a0f7c00689c900a6269a006c001000a0f7c0038b37162e26a44d28b3b009e162c2908927125224cc47e919511be02fc599800900f60e34008809b01820b840c68189166a00341a2401183560002006c00104ca013c2c58929232a0284007893311be00941708099125a258c15f87b70fea23ec49388a30afe00142be80df0846054c403855b0672144c21d842b085202240ef8067033200343d987b5063a092c1248217014a005449f8859112201e40c38e6e801b228c0078071027a04fc18d824b049207ec10b80a526461ccc3b383f6800b008c0004003a5f2000617e8005000600040078077001a013c2c38db71256027c91280af2606005a006c003003d0016000838d00da058401880038002000c0028165071a0024006802b006602ec047400d800a0594000838d01ba00340698009061600ec01c8095010609fc020400d800200140b2838d00120034185803b00de00e2006c00502ca000c000802b00de00da002c2fd003a0002001c0010a6e058400e400185fa0634009810d000a000c0008231009201f40e8836103ee17cc0704001802604341828003002604343b8853900020e2c327807d018a0cfc0ef81af0be60e0c15e8011172a0d541b8400380260434000838b0006193c2444003800600640068013021a00041c5853901ae1dc40028251010206ec9bc8ad704660a841b8802d06ca055400d80a901763df200dc03b006602c40204019802600041c580190009000e0098001071600140018019874a0744244400380260434000838b0a72035c002800d0286006400d800305b90066009810d0a72190c3ab833e8007050c00c8013021a00041c5853901ae0014128801b0006039c04e81bb01ed006e0be8207051e0d54056855a8007050c07382b50cde13046e98d911c5a37746d6800300c6016c02e80208033004c08680010716290c55081871122247c3278013021a1e04000838b000a1224402843903761b1a009c01b00320014000838b031a004c2bb852d004e417c8ab803d207a0944424888f10b600a48ad80a3084e074c08c8ecf21e6012c01a805500f100a671b80e7051e1aac00881d100d5009e296857700360014000838b1c6e06f40dd80a3052e0c8a009c01301ce0e2c10d81bd0145004e1c59157007a)) (q (ReplayFast.packedGroup 2 0x13c2be800f002202e400483650166000c170804d031a097c52f8c1d14c2298c16b8cb9057e1fd465880ab068a20240aa83f90846464423f800b01a60adc26d84d901ce1c742f0866f008a024c090896d0bf60212005cbb10001002602b8000800f000402b83830002001c00492f9197d0026000800506ca) (ReplayFast.packedGroup 0 0xbf4000826f000e0014000916f125a258c499886f1252465449388a30a46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42956 : (runProg 6 (evenMask 217) (s42956,get4 s42956 0) p42956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [39] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 27] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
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
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h64 h70 h78 h79 h84 h87 h90 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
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
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s42956 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3239 127),(R (R Z7394 u16 16) u64 64),(R u1 Z3 1)⟩,⟨(R Z1094 u87 87),(R Z4351 u22 22),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1828 107),(R Z5497 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),Z6466,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3434,Z7615,(R u84 Z187 84)⟩,⟨(R u90 Z1335 90),Z4534,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2017 u40 40),Z5661,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R Z2759 u22 22),Z6810,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u43 Z528 43),Z3684,Z7772,(R u43 Z528 43)⟩,⟨(R u90 Z1452 90),(R (R Z4952 u22 22) u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2228 107),Z5743,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2879,(R Z6974 u70 70),Z2879,Z2879⟩⟩,⟨⟨Z883,Z3861,Z883,Z883⟩,⟨(R u127 (R u79 Z1614 79) 127),Z5039,(R u127 (R u79 Z1614 79) 127),(R u127 (R u79 Z1614 79) 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5853,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3052,(R (R Z7162 u40 40) u64 64),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3294 127),Z7441,(R u65 Z27 65)⟩,⟨Z1149,(R Z4398 u87 87),Z1149,Z1149⟩,⟨Z1875,(R Z5532 u87 87),Z1875,Z1875⟩,⟨Z2634,(R Z6597 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u8 Z303 8),Z3525,Z7653,(R u8 Z303 8)⟩,⟨(R u90 Z1351 90),Z4572,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R Z2048 u111 111),Z5680,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2780,(R Z6842 u40 40),Z2780,Z2780⟩⟩,⟨⟨(R Z586 u16 16),Z3739,(R Z7793 u64 64),(R Z586 u16 16)⟩,⟨Z1481,(R Z4973 u87 87),Z1481,Z1481⟩,⟨(R u43 Z2248 43),Z5764,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u49 Z2911 49),(R Z7014 u70 70),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4064 u22 22),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1661,(R (R Z5423 u22 22) u87 87),Z1661,Z1661⟩,⟨(R u49 Z2490 49),Z6010,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3100,(R Z7317 u16 16),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3320,(R Z7485 u64 64),(R u1 Z44 1)⟩,⟨Z1165,Z4478,Z1165,Z1165⟩,⟨(R u45 Z1904 45),(R Z5551 u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u84 Z2667 84),(R Z6721 u70 70),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3585,(R Z7681 u64 64),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1383,Z4608,Z1383,Z1383⟩,⟨Z2102,Z5700,Z2102,Z2102⟩,⟨Z2810,(R Z6863 u40 40),Z2810,Z2810⟩⟩,⟨⟨(R u78 Z709 78),Z3793,(R Z7821 u40 40),(R u78 Z709 78)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5003,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2299 45),Z5784,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2970 u26 26),Z7069,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u84 Z1024 84),Z4092,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5454 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),Z6158,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7340 u16 16),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3378,(R Z7560 u64 64),(R u65 Z116 65)⟩,⟨(R u84 Z1245 84),Z4502,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1970,(R Z5574 u87 87),Z1970,Z1970⟩,⟨(R u113 Z2713 113),(R Z6770 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z489,Z3620,Z7737,Z489⟩,⟨Z1413,Z4660,Z1413,Z1413⟩,⟨Z2201,Z5721,Z2201,Z2201⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6910 u70 70),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z804 78) 79),Z3828,(R Z7848 u64 64),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5021,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u45 Z2331 45),Z5811,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u90 Z2992 90),Z7130,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u84 Z1040 84),(R (R Z4316 u22 22) u87 87),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1773,(R Z5474 u22 22),Z1773,Z1773⟩,⟨(R u49 Z2530 49),Z6406,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3188,(R (R Z7371 u16 16) u40 40),Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3246 127),(R Z7405 u40 40),(R u1 Z11 1)⟩,⟨Z1126,(R Z4360 u22 22),Z1126,Z1126⟩,⟨Z1841,(R Z5503 u22 22),Z1841,Z1841⟩,⟨(R u113 Z2602 113),(R Z6491 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3489,(R Z7626 u64 64),(R u1 Z199 1)⟩,⟨(R u90 Z1339 90),Z4548,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2023,Z5666,Z2023,Z2023⟩,⟨Z2768,Z6819,Z2768,Z2768⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z3710,Z7778,(R u107 (R u79 Z545 79) 107)⟩,⟨(R u84 Z1459 84),(R Z4957 u22 22),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u107 Z2233 107),Z5748,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2883,(R (R Z6986 u40 40) u70 70),Z2883,Z2883⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z3868,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1627,Z5044,Z1627,Z1627⟩,⟨(R (R Z2458 u16 16) u64 64),Z5863,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3075 u64 64),(R Z7184 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3298 127),(R Z7455 u40 40),(R u65 Z31 65)⟩,⟨Z1153,(R Z4408 u87 87),Z1153,Z1153⟩,⟨Z1880,(R Z5537 u87 87),Z1880,Z1880⟩,⟨Z2649,Z6614,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z310 8),Z3546,Z7660,(R u8 Z310 8)⟩,⟨(R u90 Z1356 90),Z4578,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2080,Z5684,Z2080,Z2080⟩,⟨Z2784,Z6846,Z2784,Z2784⟩⟩,⟨⟨(R Z591 u16 16),Z3759,(R Z7802 u64 64),(R Z591 u16 16)⟩,⟨Z1503,(R Z4977 u87 87),Z1503,Z1503⟩,⟨(R u43 Z2252 43),Z5769,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u113 Z2934 113),(R (R Z7022 u40 40) u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z970 84),Z4075,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1668,(R (R Z5427 u22 22) u87 87),Z1668,Z1668⟩,⟨(R u49 Z2496 49),(R Z6050 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3104,(R Z7323 u16 16),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3324,(R Z7500 u64 64),(R u65 Z65 65)⟩,⟨Z1169,Z4488,Z1169,Z1169⟩,⟨(R u109 Z1930 109),(R Z5555 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2671,Z6735,Z2671,Z2671⟩⟩,⟨⟨Z429,Z3601,(R Z7687 u64 64),Z429⟩,⟨Z1388,Z4624,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5708,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2816,(R Z6870 u40 40),Z2816,Z2816⟩⟩,⟨⟨(R u78 (R (R Z719 u70 70) u77 77) 78),Z3799,(R Z7831 u64 64),(R u78 (R (R Z719 u70 70) u77 77) 78)⟩,⟨(R u78 Z1548 78),Z5007,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2309 45),Z5796,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2975,(R Z7081 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R u84 Z1028 84),Z4102,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1744,(R Z5460 u22 22),Z1744,Z1744⟩,⟨(R u113 Z2518 113),(R (R Z6270 u16 16) u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3158,(R Z7345 u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3394,(R Z7572 u40 40),(R u65 Z127 65)⟩,⟨(R Z1275 u26 26),Z4513,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1981,(R Z5579 u87 87),Z1981,Z1981⟩,⟨(R u113 Z2720 113),(R Z6774 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3639,Z7746,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1432,Z4680,Z1432,Z1432⟩,⟨Z2205,Z5727,Z2205,Z2205⟩,⟨Z2867,(R (R Z6922 u16 16) u70 70),Z2867,Z2867⟩⟩,⟨⟨(R u79 Z813 79),Z3832,(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1574,Z5025,Z1574,Z1574⟩,⟨(R u45 Z2337 45),Z5823,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u43 Z3007 43),Z7141,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z1063 u22 22),(R Z4327 u22 22),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1781,(R Z5478 u22 22),Z1781,Z1781⟩,⟨(R u113 Z2550 113),Z6422,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3196,(R Z7375 u16 16),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R Z3258 u111 111) 127),(R Z7417 u40 40),(R u65 Z19 65)⟩,⟨Z1136,(R Z4364 u22 22),Z1136,Z1136⟩,⟨(R Z1859 u40 40),(R Z5522 u87 87),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2612 113),(R Z6546 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3496,(R Z7637 u40 40),(R u65 Z232 65)⟩,⟨(R u90 Z1343 90),Z4556,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2029,Z5670,Z2029,Z2029⟩,⟨Z2772,(R Z6828 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u107 Z554 107),Z3718,(R Z7782 u40 40),(R u107 Z554 107)⟩,⟨Z1469,(R Z4962 u22 22),Z1469,Z1469⟩,⟨(R u107 Z2240 107),Z5755,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2887,(R (R Z7000 u64 64) u70 70),Z2887,Z2887⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z3876,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R Z1647 u64 64),Z5049,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2479,(R Z5931 u40 40),Z2479,Z2479⟩,⟨Z3083,(R Z7264 u64 64),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3302,(R Z7467 u64 64),(R u1 Z36 1)⟩,⟨Z1157,Z4469,Z1157,Z1157⟩,⟨Z1885,(R Z5542 u87 87),Z1885,Z1885⟩,⟨Z2659,(R Z6650 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3557,(R Z7667 u40 40),(R (R Z349 u72 72) u87 87)⟩,⟨Z1361,Z4582,Z1361,Z1361⟩,⟨Z2087,Z5690,Z2087,Z2087⟩,⟨Z2790,Z6852,Z2790,Z2790⟩⟩,⟨⟨Z612,Z3763,(R Z7806 u40 40),Z612⟩,⟨(R Z1515 u77 77),Z4994,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u107 Z2272 107),Z5774,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2947,(R (R Z7030 u64 64) u70 70),Z2947,Z2947⟩⟩,⟨⟨(R u84 Z1016 84),Z4079,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1673,(R Z5444 u22 22),Z1673,Z1673⟩,⟨(R u113 Z2506 113),(R Z6086 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 Z3115 45),(R Z7330 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3328,Z7523,(R Z87 u70 70)⟩,⟨Z1201,Z4494,Z1201,Z1201⟩,⟨Z1949,(R Z5561 u87 87),Z1949,Z1949⟩,⟨Z2675,(R Z6742 u40 40),Z2675,Z2675⟩⟩,⟨⟨(R Z455 u77 77),Z3606,(R Z7717 u64 64),(R Z455 u77 77)⟩,⟨Z1400,Z4632,Z1400,Z1400⟩,⟨Z2155,Z5712,Z2155,Z2155⟩,⟨(R u127 Z2827 127),(R Z6877 u64 64),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u79 Z755 79),Z3813,(R (R Z7836 u40 40) u64 64),(R u79 Z755 79)⟩,⟨(R u90 Z1552 90),Z5012,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u109 Z2315 109),Z5800,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2983,Z7111,Z2983,Z2983⟩⟩,⟨⟨(R u84 Z1032 84),Z4108,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1749,(R Z5465 u22 22),Z1749,Z1749⟩,⟨Z2522,Z6302,Z2522,Z2522⟩,⟨Z3178,(R (R Z7356 u16 16) u40 40),Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z141,Z3405,Z7589,Z141⟩,⟨(R u90 Z1281 90),Z4518,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z1991 u70 70),Z5653,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2736,Z6783,Z2736,Z2736⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3652,(R Z7755 u40 40),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1439 u20 20) u26 26),Z4696,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u43 Z2214 43),Z5733,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2871,(R Z6939 u70 70),Z2871,Z2871⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3845,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1598 u15 15) u63 63),Z5030,(R (R Z1598 u15 15) u63 63),(R (R Z1598 u15 15) u63 63)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5828,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7148,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨Z1076,(R Z4332 u22 22),Z1076,Z1076⟩,⟨(R u43 Z1793 43),(R Z5485 u22 22),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2555 113),Z6438,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3202,(R (R Z7382 u16 16) u64 64),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R Z3263 u111 111) 127),Z7425,(R u65 Z23 65)⟩,⟨(R Z1144 u70 70),(R Z4384 u87 87),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1867,(R Z5527 u87 87),Z1867,Z1867⟩,⟨(R u113 Z2617 113),(R Z6567 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3506,(R Z7646 u40 40),(R u8 Z251 8)⟩,⟨(R u90 Z1347 90),Z4560,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2043 u111 111),Z5675,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2776,(R Z6838 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z565,Z3733,Z7789,Z565⟩,⟨Z1473,(R Z4968 u87 87),Z1473,Z1473⟩,⟨(R u43 Z2244 43),Z5759,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2891,(R (R Z7010 u40 40) u70 70),Z2891,Z2891⟩⟩,⟨⟨Z936,Z3881,Z936,Z936⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5419 u22 22) u87 87),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R Z2483 u111 111),Z5991,(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨Z3095,(R (R Z7306 u16 16) u64 64),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3316,(R Z7475 u40 40),(R u1 Z40 1)⟩,⟨Z1161,Z4473,Z1161,Z1161⟩,⟨Z1889,(R Z5546 u87 87),Z1889,Z1889⟩,⟨(R u84 Z2663 84),(R (R Z6671 u40 40) u64 64),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u8 Z365 8),Z3574,(R Z7674 u40 40),(R u8 Z365 8)⟩,⟨Z1369,Z4594,Z1369,Z1369⟩,⟨(R Z2098 u72 72),Z5695,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2803,Z6858,Z2803,Z2803⟩⟩,⟨⟨Z616,Z3769,(R Z7816 u64 64),Z616⟩,⟨Z1519,Z4998,Z1519,Z1519⟩,⟨(R u107 Z2276 107),Z5779,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2958,(R Z7056 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u84 Z1020 84),Z4083,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5449 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),Z6131,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 Z3137 109),(R Z7335 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3352,(R Z7545 u64 64),(R u1 Z100 1)⟩,⟨(R u8 Z1221 8),Z4498,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1962,(R Z5567 u87 87),Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R Z6764 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3616,(R Z7731 u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨Z1409,Z4650,Z1409,Z1409⟩,⟨Z2177,Z5717,Z2177,Z2177⟩,⟨Z2841,(R (R Z6885 u16 16) u70 70),Z2841,Z2841⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u111 111),Z3823,(R Z7840 u40 40),(R (R u79 (R Z772 u77 77) 79) u111 111)⟩,⟨(R u78 Z1559 78),Z5016,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2325 109),Z5805,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u90 Z2988 90),(R Z7122 u40 40),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u84 Z1036 84),Z4112,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1768,(R Z5469 u22 22),Z1768,Z1768⟩,⟨(R u49 Z2526 49),(R Z6346 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3182 u64 64),(R Z7362 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3418,(R Z7596 u64 64),(R Z165 u20 20)⟩,⟨(R u90 Z1287 90),Z4524,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z1995 u70 70),Z5657,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2748,Z6796,Z2748,Z2748⟩⟩,⟨⟨Z512,Z3658,(R Z7767 u64 64),Z512⟩,⟨(R u84 Z1447 84),Z4712,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2223 43),Z5738,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2875,(R (R Z6965 u40 40) u70 70),Z2875,Z2875⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3854,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u79 Z1604 79),Z5034,(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u109 Z2363 109),Z5841,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u107 Z3041 107),(R Z7157 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z1089 u87 87),(R Z4346 u22 22),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1815 107),(R Z5492 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,(R Z6447 u64 64),Z2575,Z2575⟩,⟨Z3208,(R (R Z7386 u16 16) u40 40),Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3241 127),(R (R Z7396 u16 16) u64 64),(R u1 Z5 1)⟩,⟨Z1122,(R Z4352 u22 22),Z1122,Z1122⟩,⟨Z1833,(R Z5499 u22 22),Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R Z6470 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3437,(R Z7617 u64 64),(R Z189 u72 72)⟩,⟨(R u90 Z1336 90),Z4536,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2018 u40 40),Z5663,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R Z2760 u22 22),(R Z6812 u40 40),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u43 Z532 43),Z3686,Z7773,(R u43 Z532 43)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z4954 u22 22),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u107 Z2229 107),Z5744,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2880,(R (R Z6976 u40 40) u70 70),Z2880,Z2880⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z3863,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R u127 (R u79 Z1617 79) 127),Z5040,(R u127 (R u79 Z1617 79) 127),(R u127 (R u79 Z1617 79) 127)⟩,⟨Z2435,Z5854,Z2435,Z2435⟩,⟨Z3067,(R Z7166 u64 64),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3295 127),(R Z7443 u64 64),(R u65 Z28 65)⟩,⟨Z1150,(R Z4400 u87 87),Z1150,Z1150⟩,⟨Z1876,(R Z5533 u87 87),Z1876,Z1876⟩,⟨Z2639,(R Z6598 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u8 Z304 8),Z3536,(R Z7654 u40 40),(R u8 Z304 8)⟩,⟨(R u90 Z1353 90),Z4574,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2076,Z5681,Z2076,Z2076⟩,⟨Z2781,Z6843,Z2781,Z2781⟩⟩,⟨⟨(R Z587 u16 16),Z3741,(R Z7795 u64 64),(R Z587 u16 16)⟩,⟨Z1489,(R Z4974 u87 87),Z1489,Z1489⟩,⟨(R u43 Z2249 43),Z5765,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2916,(R (R Z7015 u64 64) u70 70),Z2916,Z2916⟩⟩,⟨⟨(R Z959 u20 20),(R Z4068 u87 87),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1664,(R (R Z5424 u22 22) u87 87),Z1664,Z1664⟩,⟨(R u49 Z2491 49),Z6014,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3101,(R Z7318 u16 16),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3321,(R Z7487 u64 64),(R u1 Z45 1)⟩,⟨Z1166,Z4480,Z1166,Z1166⟩,⟨(R u109 Z1918 109),(R Z5552 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2668,(R (R Z6725 u40 40) u70 70),Z2668,Z2668⟩⟩,⟨⟨Z406,Z3589,Z7683,Z406⟩,⟨Z1384,Z4612,Z1384,Z1384⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5702,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2811 u63 63),Z6864,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u78 Z710 78),Z3794,(R (R Z7822 u40 40) u64 64),(R u78 Z710 78)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5004,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2300 45),Z5786,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2971 u26 26),Z7072,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u84 Z1025 84),Z4096,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5455 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6166 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7341 u16 16),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3380,(R Z7565 u64 64),(R u65 Z117 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z4503,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z1972,(R Z5575 u87 87),Z1972,Z1972⟩,⟨(R u113 Z2714 113),(R Z6771 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3632,Z7738,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1419,Z4664,Z1419,Z1419⟩,⟨Z2202,Z5722,Z2202,Z2202⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z6917 u16 16) u70 70),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z806 78) 79),Z3829,(R Z7850 u64 64),(R u79 (R u78 Z806 78) 79)⟩,⟨(R u78 Z1565 78),Z5022,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 Z2332 45),Z5812,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2993,(R Z7131 u40 40),Z2993,Z2993⟩⟩,⟨⟨(R u84 Z1041 84),(R Z4324 u22 22),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1778,(R Z5475 u22 22),Z1778,Z1778⟩,⟨(R u49 Z2531 49),Z6410,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3189,(R Z7372 u16 16),Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3250 127),(R Z7410 u64 64),(R u1 Z12 1)⟩,⟨Z1128,(R Z4361 u22 22),Z1128,Z1128⟩,⟨Z1847,(R Z5504 u22 22),Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R Z6510 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3491,(R Z7629 u64 64),(R u1 Z200 1)⟩,⟨(R u90 Z1340 90),Z4553,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2025,Z5667,Z2025,Z2025⟩,⟨Z2769,Z6821,Z2769,Z2769⟩⟩,⟨⟨(R u107 Z547 107),Z3712,Z7779,(R u107 Z547 107)⟩,⟨Z1466,(R Z4958 u22 22),Z1466,Z1466⟩,⟨(R u107 Z2234 107),Z5750,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2884,(R Z6989 u70 70),Z2884,Z2884⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z3873,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1630,Z5045,Z1630,Z1630⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5864,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3077 u64 64),Z7195,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3299 127),Z7457,(R u65 Z32 65)⟩,⟨Z1154,(R Z4412 u87 87),Z1154,Z1154⟩,⟨Z1881,(R Z5538 u87 87),Z1881,Z1881⟩,⟨(R Z2650 u20 20),(R Z6626 u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R Z326 u15 15),Z3547,(R Z7661 u40 40),(R Z326 u15 15)⟩,⟨(R u90 Z1358 90),Z4579,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2081,Z5685,Z2081,Z2081⟩,⟨Z2785,(R Z6847 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z594,Z3760,(R Z7803 u40 40),Z594⟩,⟨Z1507,Z4991,Z1507,Z1507⟩,⟨(R u107 Z2269 107),Z5770,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2937 113),(R (R Z7023 u40 40) u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u84 Z971 84),Z4076,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1669,(R (R Z5428 u22 22) u87 87),Z1669,Z1669⟩,⟨(R u49 Z2499 49),(R Z6054 u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3105,(R Z7324 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,(R Z7506 u40 40),(R u65 Z69 65)⟩,⟨Z1170,Z4490,Z1170,Z1170⟩,⟨(R u109 Z1931 109),(R Z5556 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u84 Z2672 84),Z6736,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3602,(R Z7704 u64 64),(R u65 Z434 65)⟩,⟨Z1390,Z4626,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5709,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u127 Z2818 127),(R Z6871 u40 40),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u78 (R Z720 u77 77) 78),Z3800,(R Z7832 u64 64),(R u78 (R Z720 u77 77) 78)⟩,⟨Z1549,Z5008,Z1549,Z1549⟩,⟨(R u45 Z2310 45),Z5797,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2976 90),(R Z7089 u40 40),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u84 Z1029 84),Z4103,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1745,(R Z5461 u22 22),Z1745,Z1745⟩,⟨(R u113 Z2519 113),(R (R Z6289 u16 16) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3167,(R (R Z7347 u16 16) u40 40),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3395,(R Z7577 u64 64),(R u65 Z128 65)⟩,⟨(R Z1276 u26 26),Z4514,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z1983,(R Z5581 u87 87),Z1983,Z1983⟩,⟨(R u113 Z2725 113),(R Z6776 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3641,(R Z7747 u64 64),(R u78 Z498 78)⟩,⟨(R (R Z1434 u20 20) u26 26),Z4684,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨Z2206,Z5728,Z2206,Z2206⟩,⟨Z2868,(R (R (R Z6926 u16 16) u40 40) u70 70),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z815 78),Z3833,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1577,Z5026,Z1577,Z1577⟩,⟨(R u109 Z2356 109),Z5824,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u43 Z3009 43),(R Z7144 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z1064 u22 22),(R Z4328 u22 22),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1782,(R Z5479 u22 22),Z1782,Z1782⟩,⟨(R u113 Z2551 113),(R Z6426 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3197,(R (R Z7376 u16 16) u64 64),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R Z3260 u111 111) 127),Z7420,(R u65 Z20 65)⟩,⟨Z1139,(R Z4376 u87 87),Z1139,Z1139⟩,⟨(R Z1862 u40 40),(R Z5523 u87 87),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2613 113),Z6554,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3498,(R Z7642 u64 64),(R u65 Z233 65)⟩,⟨(R u90 Z1344 90),Z4557,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2032,Z5672,Z2032,Z2032⟩,⟨Z2773,Z6829,Z2773,Z2773⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z3719,(R Z7783 u40 40),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1470,(R Z4963 u22 22),Z1470,Z1470⟩,⟨(R (R u107 Z2241 107) u111 111),Z5756,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2888,(R (R Z7003 u40 40) u70 70),Z2888,Z2888⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z3877,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5051,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2480,Z5978,Z2480,Z2480⟩,⟨Z3089,(R Z7286 u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3304,(R Z7468 u40 40),(R u1 Z37 1)⟩,⟨Z1158,Z4470,Z1158,Z1158⟩,⟨Z1886,(R Z5543 u87 87),Z1886,Z1886⟩,⟨Z2660,(R Z6658 u40 40),Z2660,Z2660⟩⟩,⟨⟨(R u8 Z354 8),Z3559,Z7671,(R u8 Z354 8)⟩,⟨Z1362,Z4583,Z1362,Z1362⟩,⟨Z2089,Z5691,Z2089,Z2089⟩,⟨Z2791,Z6853,Z2791,Z2791⟩⟩,⟨⟨Z613,Z3764,(R (R Z7807 u40 40) u64 64),Z613⟩,⟨(R Z1516 u77 77),Z4995,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u107 Z2273 107),Z5775,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2949,(R (R Z7033 u64 64) u70 70),Z2949,Z2949⟩⟩,⟨⟨(R u84 Z1017 84),Z4080,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1674,(R Z5445 u22 22),Z1674,Z1674⟩,⟨(R u113 Z2507 113),(R Z6090 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 Z3124 45),(R (R Z7331 u16 16) u64 64),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨Z88,Z3337,(R Z7533 u40 40),Z88⟩,⟨(R u8 Z1209 8),Z4495,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1950,(R Z5562 u87 87),Z1950,Z1950⟩,⟨Z2681,(R Z6747 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z459,Z3613,(R (R Z7722 u40 40) u64 64),Z459⟩,⟨Z1401,Z4636,Z1401,Z1401⟩,⟨Z2174,Z5713,Z2174,Z2174⟩,⟨(R u127 Z2830 127),(R Z6880 u64 64),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u79 Z756 79),Z3816,(R Z7837 u40 40),(R u79 Z756 79)⟩,⟨(R u78 Z1553 78),Z5013,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2316 109),Z5802,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2984,(R Z7112 u40 40),Z2984,Z2984⟩⟩,⟨⟨(R u84 Z1033 84),Z4109,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1754,(R Z5466 u22 22),Z1754,Z1754⟩,⟨(R u49 Z2523 49),(R Z6326 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3179 u64 64),(R Z7358 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3412,Z7590,(R u8 Z146 8)⟩,⟨(R u90 Z1283 90),Z4520,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z1992 u70 70),Z5654,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2737,(R Z6787 u40 40),Z2737,Z2737⟩⟩,⟨⟨(R u78 Z503 78),Z3653,(R (R Z7758 u40 40) u64 64),(R u78 Z503 78)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z4698,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u43 Z2216 43),Z5734,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2872,(R (R Z6945 u64 64) u70 70),Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3847,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1599,Z5031,Z1599,Z1599⟩,⟨(R u109 Z2360 109),Z5829,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u107 Z3033 107),Z7149,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1077,(R Z4337 u22 22),Z1077,Z1077⟩,⟨(R u43 Z1802 43),(R Z5486 u22 22),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2556 113),Z6442,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3205,(R (R Z7383 u16 16) u40 40),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3291 127),Z7426,(R u65 Z24 65)⟩,⟨(R Z1145 u70 70),(R Z4388 u87 87),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1869,(R Z5528 u87 87),Z1869,Z1869⟩,⟨Z2626,Z6570,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z260 8),Z3517,Z7648,(R u8 Z260 8)⟩,⟨(R u90 Z1348 90),Z4564,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2044 u111 111),Z5676,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2777,Z6839,Z2777,Z2777⟩⟩,⟨⟨Z568,Z3735,(R Z7790 u64 64),Z568⟩,⟨Z1474,(R Z4969 u87 87),Z1474,Z1474⟩,⟨(R u43 Z2245 43),Z5761,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2892,(R Z7011 u70 70),Z2892,Z2892⟩⟩,⟨⟨Z953,Z3934,Z953,Z953⟩,⟨Z1653,(R (R Z5420 u22 22) u87 87),Z1653,Z1653⟩,⟨(R Z2484 u111 111),(R Z6005 u40 40),(R Z2484 u111 111),(R Z2484 u111 111)⟩,⟨Z3096,(R Z7307 u16 16),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3317,(R Z7476 u40 40),(R u1 Z41 1)⟩,⟨Z1162,Z4474,Z1162,Z1162⟩,⟨Z1890,(R Z5547 u87 87),Z1890,Z1890⟩,⟨(R u84 Z2664 84),(R Z6698 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3575,(R Z7675 u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1371,Z4600,Z1371,Z1371⟩,⟨(R Z2099 u72 72),Z5696,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2806,Z6859,Z2806,Z2806⟩⟩,⟨⟨Z617,Z3771,(R Z7817 u64 64),Z617⟩,⟨Z1523,Z4999,Z1523,Z1523⟩,⟨(R u107 Z2277 107),Z5780,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2960,(R (R Z7062 u16 16) u40 40),Z2960,Z2960⟩⟩,⟨⟨(R u84 Z1021 84),Z4084,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5450 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6146 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3139 109),(R (R Z7337 u16 16) u40 40),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3357,(R Z7546 u40 40),(R u1 Z102 1)⟩,⟨(R (R Z1223 u20 20) u22 22),Z4499,(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨Z1963,(R Z5568 u87 87),Z1963,Z1963⟩,⟨(R u49 Z2700 49),(R Z6765 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3617,Z7733,(R (R Z484 u14 14) u26 26)⟩,⟨Z1410,Z4652,Z1410,Z1410⟩,⟨Z2178,Z5718,Z2178,Z2178⟩,⟨Z2844,(R (R Z6895 u40 40) u70 70),Z2844,Z2844⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u111 111),Z3825,(R (R Z7841 u40 40) u64 64),(R (R u79 (R Z773 u77 77) 79) u111 111)⟩,⟨(R u78 Z1561 78),Z5017,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z5807,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z2989,Z7125,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z1037 84),Z4114,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1769,(R Z5470 u22 22),Z1769,Z1769⟩,⟨(R u49 Z2527 49),Z6350,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3184 u64 64),(R (R Z7364 u16 16) u40 40),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3427,(R Z7604 u64 64),(R u84 Z175 84)⟩,⟨Z1293,Z4528,Z1293,Z1293⟩,⟨Z1996,Z5658,Z1996,Z1996⟩,⟨Z2755,(R Z6800 u40 40),Z2755,Z2755⟩⟩,⟨⟨(R u43 Z516 43),Z3672,(R Z7768 u64 64),(R u43 Z516 43)⟩,⟨(R u84 Z1448 84),Z4716,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u43 Z2224 43),Z5739,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2876,(R (R Z6970 u64 64) u70 70),Z2876,Z2876⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3858,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u79 Z1608 79) 127),Z5036,(R u127 (R u79 Z1608 79) 127),(R u127 (R u79 Z1608 79) 127)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5843,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7158 u40 40),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R Z1090 u87 87),(R Z4348 u22 22),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1818 107),(R Z5494 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),Z6454,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3209,(R (R (R Z7387 u16 16) u40 40) u64 64),Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3242 127),(R (R Z7397 u16 16) u64 64),(R u1 Z8 1)⟩,⟨Z1123,(R Z4355 u22 22),Z1123,Z1123⟩,⟨Z1837,(R Z5500 u22 22),Z1837,Z1837⟩,⟨(R u49 Z2590 49),(R Z6489 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z194,Z3439,(R Z7618 u40 40),Z194⟩,⟨(R u90 Z1337 90),Z4540,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2020 u40 40),Z5664,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2762,Z6815,Z2762,Z2762⟩⟩,⟨⟨(R Z533 u15 15),Z3707,(R Z7775 u64 64),(R Z533 u15 15)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z4955 u22 22),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u107 Z2230 107),Z5745,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2881,(R (R Z6981 u64 64) u70 70),Z2881,Z2881⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z3864,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1625,Z5042,Z1625,Z1625⟩,⟨(R (R Z2456 u40 40) u64 64),Z5855,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3073 u64 64),(R Z7169 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3296 127),Z7445,(R u65 Z29 65)⟩,⟨Z1151,(R Z4402 u87 87),Z1151,Z1151⟩,⟨Z1878,(R Z5534 u87 87),Z1878,Z1878⟩,⟨Z2640,(R Z6599 u64 64),Z2640,Z2640⟩⟩,⟨⟨(R u8 Z306 8),Z3543,Z7656,(R u8 Z306 8)⟩,⟨(R u90 Z1354 90),Z4576,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2077,Z5682,Z2077,Z2077⟩,⟨Z2782,Z6844,Z2782,Z2782⟩⟩,⟨⟨(R Z588 u16 16),Z3756,(R Z7796 u64 64),(R Z588 u16 16)⟩,⟨Z1494,(R Z4975 u87 87),Z1494,Z1494⟩,⟨(R u43 Z2250 43),Z5766,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2924 113),(R (R Z7016 u40 40) u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z960 u20 20),Z4073,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1665,(R (R Z5425 u22 22) u87 87),Z1665,Z1665⟩,⟨(R u49 Z2492 49),Z6018,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3102,(R Z7320 u16 16),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3322,(R Z7488 u64 64),(R u65 Z63 65)⟩,⟨Z1167,Z4482,Z1167,Z1167⟩,⟨(R u109 Z1924 109),(R Z5553 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u84 Z2669 84),(R (R Z6730 u64 64) u70 70),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u1 Z414 1),Z3598,(R Z7684 u64 64),(R u1 Z414 1)⟩,⟨Z1385,Z4614,Z1385,Z1385⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5703,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2812 u63 63),(R Z6868 u64 64),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u78 Z713 78),Z3795,(R Z7826 u64 64),(R u78 Z713 78)⟩,⟨(R u90 Z1546 90),Z5005,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 Z2303 45),Z5790,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2972 u26 26),Z7073,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u84 Z1026 84),Z4098,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1731,(R Z5458 u22 22),Z1731,Z1731⟩,⟨(R u113 Z2516 113),Z6182,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 Z3150 109),(R (R Z7342 u16 16) u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3382,Z7568,(R u65 Z118 65)⟩,⟨Z1254,Z4504,Z1254,Z1254⟩,⟨Z1975,(R Z5577 u87 87),Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R Z6772 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3633,(R Z7740 u64 64),(R u78 Z492 78)⟩,⟨Z1420,Z4668,Z1420,Z1420⟩,⟨Z2203,Z5723,Z2203,Z2203⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z6918 u16 16) u70 70),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z807 78) 79),Z3830,(R Z7851 u64 64),(R u79 (R u78 Z807 78) 79)⟩,⟨Z1572,Z5023,Z1572,Z1572⟩,⟨(R u45 Z2334 45),Z5814,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2999,Z7135,Z2999,Z2999⟩⟩,⟨⟨Z1042,(R Z4325 u22 22),Z1042,Z1042⟩,⟨Z1779,(R Z5476 u22 22),Z1779,Z1779⟩,⟨(R u49 Z2532 49),Z6414,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3191,(R Z7373 u16 16),Z3191,Z3191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 Z3252 127),Z7413,(R u1 Z14 1)⟩,⟨Z1132,(R Z4362 u22 22),Z1132,Z1132⟩,⟨Z1853,(R Z5506 u22 22),Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R Z6530 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3493,(R Z7632 u64 64),(R u1 Z201 1)⟩,⟨(R u90 Z1341 90),Z4554,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2026,Z5668,Z2026,Z2026⟩,⟨Z2770,(R Z6823 u40 40),Z2770,Z2770⟩⟩,⟨⟨(R u107 Z548 107),Z3713,Z7780,(R u107 Z548 107)⟩,⟨Z1467,(R Z4960 u22 22),Z1467,Z1467⟩,⟨(R u107 Z2238 107),Z5753,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2885,(R (R Z6991 u64 64) u70 70),Z2885,Z2885⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z3874,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1636,Z5047,Z1636,Z1636⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5866,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3078 u64 64),Z7230,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3300 127),Z7458,(R u65 Z34 65)⟩,⟨Z1155,(R Z4414 u87 87),Z1155,Z1155⟩,⟨Z1882,(R Z5539 u87 87),Z1882,Z1882⟩,⟨(R Z2651 u20 20),(R Z6630 u40 40),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u79 Z341 79),Z3553,Z7663,(R u79 Z341 79)⟩,⟨(R u90 Z1359 90),Z4580,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2083,Z5688,Z2083,Z2083⟩,⟨Z2786,Z6848,Z2786,Z2786⟩⟩,⟨⟨Z602,Z3761,(R Z7804 u40 40),Z602⟩,⟨Z1510,Z4992,Z1510,Z1510⟩,⟨(R u107 Z2270 107),Z5771,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2942,(R (R Z7024 u40 40) u70 70),Z2942,Z2942⟩⟩,⟨⟨Z982,Z4077,Z982,Z982⟩,⟨Z1671,(R (R Z5429 u22 22) u87 87),Z1671,Z1671⟩,⟨(R u49 Z2502 49),(R (R Z6078 u40 40) u70 70),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u45 Z3111 45),(R (R Z7326 u16 16) u40 40),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3326,(R Z7511 u64 64),(R u65 Z70 65)⟩,⟨Z1172,Z4492,Z1172,Z1172⟩,⟨Z1939,(R Z5557 u87 87),Z1939,Z1939⟩,⟨(R u84 Z2673 84),Z6738,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3603,(R Z7711 u64 64),(R u65 Z440 65)⟩,⟨Z1397,Z4628,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5710,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2819,(R Z6872 u40 40),Z2819,Z2819⟩⟩,⟨⟨(R u78 (R (R Z721 u70 70) u77 77) 78),Z3810,(R Z7833 u40 40),(R u78 (R (R Z721 u70 70) u77 77) 78)⟩,⟨(R u90 Z1550 90),Z5009,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u45 Z2312 45),Z5798,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2978,Z7097,Z2978,Z2978⟩⟩,⟨⟨(R u84 Z1030 84),Z4104,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1746,(R Z5462 u22 22),Z1746,Z1746⟩,⟨(R u113 Z2520 113),(R (R Z6291 u16 16) u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3176,(R Z7354 u16 16),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3397,Z7583,(R u65 Z130 65)⟩,⟨(R Z1278 u26 26),Z4515,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1986,(R Z5582 u87 87),Z1986,Z1986⟩,⟨(R u113 Z2726 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z500,Z3642,(R Z7748 u40 40),Z500⟩,⟨(R (R Z1435 u20 20) u26 26),Z4688,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u43 Z2212 43),Z5730,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2869,(R (R Z6929 u16 16) u70 70),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z816 78),Z3842,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1583,Z5027,Z1583,Z1583⟩,⟨(R u109 Z2357 109),Z5825,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u43 Z3019 43),(R Z7146 u40 40),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z1065 u22 22),(R Z4329 u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1784,(R Z5482 u22 22),Z1784,Z1784⟩,⟨(R u113 Z2553 113),Z6430,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3198,(R (R Z7377 u16 16) u40 40),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R Z3261 u111 111) 127),(R Z7422 u64 64),(R u65 Z21 65)⟩,⟨(R Z1142 u70 70),(R Z4378 u87 87),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R Z1863 u40 40),(R Z5524 u87 87),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2614 113),(R Z6565 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3500,Z7643,(R u65 Z239 65)⟩,⟨(R u90 Z1345 90),Z4558,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2038,Z5673,Z2038,Z2038⟩,⟨Z2774,(R Z6833 u40 40),Z2774,Z2774⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z3721,(R (R Z7786 u40 40) u64 64),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1471,(R Z4964 u22 22),Z1471,Z1471⟩,⟨Z2242,Z5757,Z2242,Z2242⟩,⟨Z2889,(R Z7005 u70 70),Z2889,Z2889⟩⟩,⟨⟨(R u90 Z926 90),Z3878,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5052,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2481,Z5989,Z2481,Z2481⟩,⟨Z3090,(R Z7295 u16 16),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3307,(R Z7473 u64 64),(R u1 Z38 1)⟩,⟨Z1159,Z4471,Z1159,Z1159⟩,⟨Z1887,(R Z5544 u87 87),Z1887,Z1887⟩,⟨(R u84 Z2661 84),(R (R Z6669 u40 40) u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u8 Z356 8),Z3561,(R Z7672 u64 64),(R u8 Z356 8)⟩,⟨Z1364,Z4584,Z1364,Z1364⟩,⟨Z2092,Z5693,Z2092,Z2092⟩,⟨Z2794,(R Z6855 u64 64),Z2794,Z2794⟩⟩,⟨⟨Z614,Z3765,(R Z7811 u64 64),Z614⟩,⟨(R Z1517 u77 77),Z4996,(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u107 Z2274 107),Z5776,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2952,(R (R Z7035 u64 64) u70 70),Z2952,Z2952⟩⟩,⟨⟨(R u84 Z1018 84),Z4081,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1675,(R Z5446 u22 22),Z1675,Z1675⟩,⟨(R u113 Z2508 113),(R (R Z6098 u64 64) u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 Z3125 45),(R Z7333 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3339,Z7535,(R u1 Z91 1)⟩,⟨Z1210,Z4496,Z1210,Z1210⟩,⟨Z1953,(R Z5563 u87 87),Z1953,Z1953⟩,⟨(R u49 Z2682 49),Z6754,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z463,Z3614,(R Z7726 u64 64),Z463⟩,⟨Z1407,Z4640,Z1407,Z1407⟩,⟨Z2175,Z5714,Z2175,Z2175⟩,⟨(R Z2836 u87 87),(R Z6882 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u79 Z758 79),Z3817,(R Z7838 u40 40),(R u79 Z758 79)⟩,⟨(R u78 Z1555 78),Z5014,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2322 109),Z5803,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2985 90),Z7114,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u84 Z1034 84),Z4110,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1755,(R Z5467 u22 22),Z1755,Z1755⟩,⟨(R u49 Z2524 49),Z6330,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3180 u64 64),(R Z7360 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3413,(R Z7591 u40 40),(R u8 Z152 8)⟩,⟨(R u90 Z1284 90),Z4521,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z1993 u70 70),Z5655,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2745,Z6790,Z2745,Z2745⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3654,(R Z7762 u64 64),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1442 90),Z4700,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2219 43),Z5735,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2873,(R (R Z6953 u40 40) u70 70),Z2873,Z2873⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3848,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u79 Z1601 79),Z5032,(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R u109 Z2361 109),Z5830,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u107 Z3035 107),(R Z7151 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1078,(R Z4338 u22 22),Z1078,Z1078⟩,⟨(R u43 Z1804 43),(R Z5488 u22 22),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2557 113),(R Z6445 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3206,(R (R Z7384 u16 16) u40 40),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3292 127),(R Z7428 u40 40),(R u65 Z25 65)⟩,⟨(R Z1146 u70 70),(R Z4392 u87 87),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1870,(R Z5529 u87 87),Z1870,Z1870⟩,⟨Z2628,(R Z6578 u40 40),Z2628,Z2628⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3519,(R Z7651 u64 64),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1349 90),Z4568,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2046 u111 111),Z5677,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2778,Z6840,Z2778,Z2778⟩⟩,⟨⟨Z573,Z3737,Z7791,Z573⟩,⟨Z1475,(R Z4970 u87 87),Z1475,Z1475⟩,⟨(R u43 Z2246 43),Z5762,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2893,(R Z7012 u70 70),Z2893,Z2893⟩⟩,⟨⟨Z954,Z3962,Z954,Z954⟩,⟨Z1659,(R (R Z5421 u22 22) u87 87),Z1659,Z1659⟩,⟨(R Z2485 u111 111),(R Z6006 u40 40),(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨Z3097,(R Z7308 u16 16),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3318,(R (R Z7478 u40 40) u64 64),(R u1 Z42 1)⟩,⟨Z1163,Z4475,Z1163,Z1163⟩,⟨(R u45 Z1892 45),(R Z5548 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2665,(R Z6706 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3581,(R Z7676 u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1381,Z4602,Z1381,Z1381⟩,⟨(R Z2100 u72 72),Z5698,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2808 u63 63),Z6860,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u45 Z637 45),Z3773,(R Z7818 u40 40),(R u45 Z637 45)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5000,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2278 107),Z5781,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2963,(R (R Z7067 u16 16) u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u84 Z1022 84),Z4088,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5451 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2512 113),Z6150,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3141 109),(R Z7338 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3372,(R Z7555 u40 40),(R u1 Z104 1)⟩,⟨(R u84 Z1238 84),Z4500,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z1964 u40 40),(R Z5572 u87 87),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2708 113),(R Z6767 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3618,Z7734,(R (R Z485 u14 14) u26 26)⟩,⟨Z1411,Z4654,Z1411,Z1411⟩,⟨Z2195,Z5719,Z2195,Z2195⟩,⟨Z2847,(R (R Z6900 u64 64) u70 70),Z2847,Z2847⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),Z3826,(R (R Z7842 u40 40) u64 64),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5018,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨Z2329,Z5808,Z2329,Z2329⟩,⟨(R u90 Z2990 90),(R Z7127 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u84 Z1038 84),Z4116,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1771,(R Z5471 u22 22),Z1771,Z1771⟩,⟨(R u49 Z2528 49),(R Z6378 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3185,(R Z7366 u16 16),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3432,(R Z7611 u64 64),(R u84 Z177 84)⟩,⟨Z1306,Z4530,Z1306,Z1306⟩,⟨Z2008,Z5659,Z2008,Z2008⟩,⟨(R Z2756 u22 22),Z6806,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u43 Z521 43),Z3680,(R Z7770 u40 40),(R u43 Z521 43)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z4722,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u43 Z2225 43),Z5740,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2877,(R Z6972 u70 70),Z2877,Z2877⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3859,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u79 Z1610 79),Z5037,(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5845,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7160 u40 40),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R Z1091 u87 87),(R Z4349 u22 22),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1819 107),(R Z5495 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2577 49),Z6458,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3210,(R (R Z7391 u16 16) u64 64),Z3210,Z3210⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3244 127),Z7398,(R u1 Z9 1)⟩,⟨Z1125,(R Z4356 u22 22),Z1125,Z1125⟩,⟨Z1840,(R Z5501 u22 22),Z1840,Z1840⟩,⟨(R u49 Z2591 49),(R Z6490 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3488,(R (R Z7622 u40 40) u64 64),(R u1 Z195 1)⟩,⟨(R u90 Z1338 90),Z4544,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2021 u40 40),Z5665,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2764,(R Z6817 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u107 Z542 107),Z3708,(R Z7776 u40 40),(R u107 Z542 107)⟩,⟨(R u90 Z1455 90),(R Z4956 u22 22),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2232 107),Z5747,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2882,(R Z6984 u70 70),Z2882,Z2882⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z3866,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1626,Z5043,Z1626,Z1626⟩,⟨(R (R Z2457 u16 16) u40 40),Z5860,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3074 u64 64),(R (R Z7182 u16 16) u40 40),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3297 127),(R Z7452 u64 64),(R u65 Z30 65)⟩,⟨Z1152,(R Z4404 u87 87),Z1152,Z1152⟩,⟨Z1879,(R Z5536 u87 87),Z1879,Z1879⟩,⟨Z2645,(R Z6606 u40 40),Z2645,Z2645⟩⟩,⟨⟨(R u8 Z307 8),Z3545,(R Z7659 u64 64),(R u8 Z307 8)⟩,⟨(R u90 Z1355 90),Z4577,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2078,Z5683,Z2078,Z2078⟩,⟨Z2783,Z6845,Z2783,Z2783⟩⟩,⟨⟨(R Z590 u16 16),Z3758,(R Z7797 u40 40),(R Z590 u16 16)⟩,⟨Z1497,(R Z4976 u87 87),Z1497,Z1497⟩,⟨(R u43 Z2251 43),Z5768,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2928 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z962,Z4074,Z962,Z962⟩,⟨Z1666,(R (R Z5426 u22 22) u87 87),Z1666,Z1666⟩,⟨(R u49 Z2495 49),(R Z6026 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3103,(R Z7321 u16 16),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3323,Z7491,(R u65 Z64 65)⟩,⟨Z1168,Z4484,Z1168,Z1168⟩,⟨(R u109 Z1925 109),(R Z5554 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u84 Z2670 84),(R Z6732 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u1 Z420 1),Z3599,(R Z7686 u64 64),(R u1 Z420 1)⟩,⟨Z1387,Z4616,Z1387,Z1387⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5705,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u127 Z2815 127),(R Z6869 u40 40),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u78 (R (R Z718 u70 70) u77 77) 78),Z3797,(R Z7829 u64 64),(R u78 (R (R Z718 u70 70) u77 77) 78)⟩,⟨Z1547,Z5006,Z1547,Z1547⟩,⟨(R u45 Z2306 45),Z5794,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2973,(R Z7076 u40 40),Z2973,Z2973⟩⟩,⟨⟨(R u84 Z1027 84),Z4100,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1742,(R Z5459 u22 22),Z1742,Z1742⟩,⟨(R u113 Z2517 113),(R Z6242 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 Z3151 109),(R Z7344 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3392,Z7569,(R u65 Z126 65)⟩,⟨Z1266,Z4508,Z1266,Z1266⟩,⟨Z1980,(R Z5578 u87 87),Z1980,Z1980⟩,⟨(R u113 Z2719 113),(R (R Z6773 u16 16) u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3635,Z7743,(R u78 Z496 78)⟩,⟨Z1423,Z4676,Z1423,Z1423⟩,⟨Z2204,Z5726,Z2204,Z2204⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z6920 u16 16) u70 70),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u79 Z810 79),Z3831,(R u79 Z810 79),(R u79 Z810 79)⟩,⟨Z1573,Z5024,Z1573,Z1573⟩,⟨(R u45 Z2335 45),Z5818,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u43 Z3002 43),(R Z7139 u40 40),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z1057,(R Z4326 u22 22),Z1057,Z1057⟩,⟨Z1780,(R Z5477 u22 22),Z1780,Z1780⟩,⟨(R u113 Z2549 113),Z6418,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3195,(R Z7374 u16 16),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3255 127),Z7414,(R u1 Z18 1)⟩,⟨Z1134,(R Z4363 u22 22),Z1134,Z1134⟩,⟨(R Z1858 u40 40),(R Z5521 u87 87),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2605 113),Z6534,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3495,Z7636,(R u1 Z206 1)⟩,⟨(R u90 Z1342 90),Z4555,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2028,Z5669,Z2028,Z2028⟩,⟨Z2771,Z6826,Z2771,Z2771⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z3716,(R Z7781 u64 64),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1468,(R Z4961 u22 22),Z1468,Z1468⟩,⟨(R u107 Z2239 107),Z5754,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2886,(R Z6993 u70 70),Z2886,Z2886⟩⟩,⟨⟨(R u84 Z922 84),Z3875,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1646 u16 16),Z5048,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2476,Z5903,Z2476,Z2476⟩,⟨Z3079,Z7249,Z3079,Z3079⟩⟩⟩,⟨⟨⟨Z35,Z3301,(R Z7460 u64 64),Z35⟩,⟨Z1156,(R Z4416 u87 87),Z1156,Z1156⟩,⟨Z1884,(R Z5540 u87 87),Z1884,Z1884⟩,⟨(R Z2652 u20 20),Z6642,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u79 Z344 79),Z3555,(R Z7666 u64 64),(R u79 Z344 79)⟩,⟨Z1360,Z4581,Z1360,Z1360⟩,⟨Z2086,Z5689,Z2086,Z2086⟩,⟨Z2787,(R Z6850 u40 40),Z2787,Z2787⟩⟩,⟨⟨Z607,Z3762,(R Z7805 u40 40),Z607⟩,⟨(R Z1513 u77 77),Z4993,(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u107 Z2271 107),Z5772,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2946,(R (R (R Z7026 u40 40) u64 64) u70 70),Z2946,Z2946⟩⟩,⟨⟨(R Z988 u87 87),Z4078,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1672,(R Z5443 u22 22),Z1672,Z1672⟩,⟨(R u49 Z2505 49),(R Z6082 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 Z3113 45),(R Z7329 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3327,(R Z7516 u40 40),(R u65 Z71 65)⟩,⟨Z1173,Z4493,Z1173,Z1173⟩,⟨Z1943,(R Z5560 u87 87),Z1943,Z1943⟩,⟨(R u84 Z2674 84),Z6740,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3604,Z7715,(R u65 Z446 65)⟩,⟨Z1398,Z4630,Z1398,Z1398⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5711,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u127 Z2821 127),(R (R Z6873 u40 40) u64 64),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),Z3811,(R Z7834 u40 40),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5010,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u109 Z2314 109),Z5799,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u90 Z2979 90),(R Z7101 u40 40),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u84 Z1031 84),Z4106,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1748,(R Z5464 u22 22),Z1748,Z1748⟩,⟨(R u113 Z2521 113),Z6298,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3177,(R Z7355 u16 16),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z139,Z3399,(R Z7587 u64 64),Z139⟩,⟨(R Z1279 u26 26),Z4516,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z1990,(R Z5584 u87 87),Z1990,Z1990⟩,⟨Z2734,Z6780,Z2734,Z2734⟩⟩,⟨⟨(R u90 Z501 90),Z3649,(R Z7753 u64 64),(R u90 Z501 90)⟩,⟨(R (R Z1437 u20 20) u26 26),Z4694,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u43 Z2213 43),Z5732,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2870,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z819 78),Z3843,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1597 u15 15) u63 63),Z5029,(R (R Z1597 u15 15) u63 63),(R (R Z1597 u15 15) u63 63)⟩,⟨(R u109 Z2358 109),Z5826,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u107 Z3028 107),Z7147,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z1067 u22 22),(R Z4330 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u43 Z1789 43),(R Z5483 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),Z6434,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3199,(R Z7378 u16 16),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R Z3262 u111 111) 127),Z7423,(R u65 Z22 65)⟩,⟨Z1143,(R Z4380 u87 87),Z1143,Z1143⟩,⟨Z1864,(R Z5526 u87 87),Z1864,Z1864⟩,⟨(R u113 Z2616 113),(R Z6566 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z3501,Z7644,(R (R Z244 u70 70) u77 77)⟩,⟨(R u90 Z1346 90),Z4559,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2041,Z5674,Z2041,Z2041⟩,⟨Z2775,Z6836,Z2775,Z2775⟩⟩,⟨⟨(R u107 Z558 107),Z3724,Z7787,(R u107 Z558 107)⟩,⟨Z1472,(R Z4967 u87 87),Z1472,Z1472⟩,⟨(R u43 Z2243 43),Z5758,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2890,(R (R Z7008 u64 64) u70 70),Z2890,Z2890⟩⟩,⟨⟨(R u90 Z927 90),Z3879,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5054,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2482 u111 111),Z5990,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3091,(R (R Z7301 u16 16) u40 40),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3309,(R Z7474 u40 40),(R u1 Z39 1)⟩,⟨Z1160,Z4472,Z1160,Z1160⟩,⟨Z1888,(R Z5545 u87 87),Z1888,Z1888⟩,⟨Z2662,(R (R Z6670 u40 40) u64 64),Z2662,Z2662⟩⟩,⟨⟨(R u8 Z359 8),Z3572,(R Z7673 u40 40),(R u8 Z359 8)⟩,⟨Z1365,Z4592,Z1365,Z1365⟩,⟨(R Z2097 u72 72),Z5694,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2797,(R Z6857 u40 40),Z2797,Z2797⟩⟩,⟨⟨Z615,Z3767,(R Z7814 u64 64),Z615⟩,⟨(R Z1518 u77 77),Z4997,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u107 Z2275 107),Z5777,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2957,(R (R Z7036 u64 64) u70 70),Z2957,Z2957⟩⟩,⟨⟨(R u84 Z1019 84),Z4082,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1678,(R Z5448 u22 22),Z1678,Z1678⟩,⟨(R u113 Z2509 113),Z6118,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R Z7334 u16 16),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3351,(R Z7538 u64 64),(R u1 Z92 1)⟩,⟨(R u8 Z1211 8),Z4497,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1961,(R Z5564 u87 87),Z1961,Z1961⟩,⟨(R u49 Z2688 49),(R Z6758 u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z474,Z3615,(R Z7729 u64 64),Z474⟩,⟨Z1408,Z4644,Z1408,Z1408⟩,⟨Z2176,Z5715,Z2176,Z2176⟩,⟨Z2840,(R Z6883 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u79 Z767 79),Z3818,(R (R Z7839 u40 40) u64 64),(R u79 Z767 79)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5015,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u109 Z2323 109),Z5804,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u90 Z2987 90),(R Z7117 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u84 Z1035 84),Z4111,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1756,(R Z5468 u22 22),Z1756,Z1756⟩,⟨(R u49 Z2525 49),Z6338,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3181 u64 64),(R (R Z7361 u16 16) u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3417,Z7594,(R u8 Z159 8)⟩,⟨(R u90 Z1286 90),Z4522,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z1994 u70 70),Z5656,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2746,(R Z6792 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u90 Z505 90),Z3656,(R Z7765 u64 64),(R u90 Z505 90)⟩,⟨(R u90 Z1443 90),Z4704,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2222 43),Z5736,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2874,(R (R Z6958 u64 64) u70 70),Z2874,Z2874⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3849,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 Z1602 127),Z5033,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5835,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7152 u40 40),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z1088,(R Z4340 u22 22),Z1088,Z1088⟩,⟨Z1807,(R Z5489 u22 22),Z1807,Z1807⟩,⟨(R u113 Z2558 113),(R Z6446 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3207,(R (R Z7385 u16 16) u40 40),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3293 127),(R Z7433 u64 64),(R u65 Z26 65)⟩,⟨(R Z1147 u70 70),(R Z4396 u87 87),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1874,(R Z5530 u87 87),Z1874,Z1874⟩,⟨Z2633,Z6586,Z2633,Z2633⟩⟩,⟨⟨Z300,Z3521,Z7652,Z300⟩,⟨(R u90 Z1350 90),Z4570,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R Z2047 u111 111),Z5678,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2779,Z6841,Z2779,Z2779⟩⟩,⟨⟨Z579,Z3738,Z7792,Z579⟩,⟨Z1477,(R Z4971 u87 87),Z1477,Z1477⟩,⟨(R u43 Z2247 43),Z5763,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u49 Z2902 49),(R Z7013 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4062 u22 22),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1660,(R (R Z5422 u22 22) u87 87),Z1660,Z1660⟩,⟨(R Z2486 u111 111),(R Z6007 u40 40),(R Z2486 u111 111),(R Z2486 u111 111)⟩,⟨Z3099,(R (R Z7314 u16 16) u40 40),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3319,(R Z7482 u64 64),(R u1 Z43 1)⟩,⟨Z1164,Z4476,Z1164,Z1164⟩,⟨(R u45 Z1898 45),(R Z5549 u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2666,(R (R Z6715 u16 16) u70 70),Z2666,Z2666⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3582,(R (R Z7677 u40 40) u64 64),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1382,Z4604,Z1382,Z1382⟩,⟨(R Z2101 u72 72),Z5699,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2809 u63 63),(R Z6862 u64 64),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u45 Z638 45),Z3774,(R Z7819 u40 40),(R u45 Z638 45)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5002,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨Z2294,Z5783,Z2294,Z2294⟩,⟨(R Z2968 u26 26),Z7068,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u84 Z1023 84),Z4090,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5452 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),Z6154,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7339 u16 16),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3375,(R (R Z7556 u40 40) u64 64),(R u65 Z115 65)⟩,⟨(R u84 Z1240 84),Z4501,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z1967 u40 40),(R Z5573 u87 87),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2712 113),(R Z6769 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3619,(R Z7735 u40 40),(R u78 Z486 78)⟩,⟨Z1412,Z4656,Z1412,Z1412⟩,⟨Z2196,Z5720,Z2196,Z2196⟩,⟨Z2853,(R Z6902 u70 70),Z2853,Z2853⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z3827,(R Z7847 u64 64),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u90 Z1563 90),Z5019,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 Z2330 45),Z5809,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u90 Z2991 90),Z7128,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u84 Z1039 84),(R (R Z4314 u22 22) u87 87),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1772,(R Z5473 u22 22),Z1772,Z1772⟩,⟨(R u49 Z2529 49),Z6402,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3186,(R (R Z7369 u16 16) u64 64),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3433,(R Z7612 u40 40),(R u84 Z183 84)⟩,⟨(R u90 Z1334 90),Z4532,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2015,Z5660,Z2015,Z2015⟩,⟨(R Z2757 u22 22),Z6808,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u43 Z522 43),Z3683,Z7771,(R u43 Z522 43)⟩,⟨(R u90 Z1451 90),Z4724,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2226 107),Z5741,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2878,(R Z6973 u70 70),Z2878,Z2878⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3860,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 Z1611 127),Z5038,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5850,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u107 Z3045 107),(R Z7161 u40 40),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1093,(R Z4350 u22 22),Z1093,Z1093⟩,⟨(R u107 Z1827 107),(R Z5496 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2578 49),Z6462,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u127 Z3238 127),(R Z7393 u16 16),(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42956 ok42956)
